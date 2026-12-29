// Independent audit: read 70-byte records from million.py --export.
// Construct the required signed supports directly. No finite field library,
// no imported Python decoding routines and no reliance on catalogue ordering.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <stdexcept>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
using namespace std;
using u64=uint64_t;
using Word=array<u64,8>;
constexpr int n=511,Q=1024,h=63;
constexpr u64 omni=(1ULL<<33)-1;
inline bool eval(const Word&w,int i){return (w[i/64]>>(i%64))&1;}
Word word(auto f){
    Word w{};
    for(int i=0;i<n;i++)if(f(i))w[i/64]|=1ULL<<(i%64);
    return w;
}
bool alt(unsigned i,unsigned j){
    int a=0;
    for(int k=0;k<6;k++)a^=(i>>k)&(j>>(k^1))&1;
    return a;
}
// For each address (s,t), s=0 means all plus, t!=0 means one plus,
// and t=0 with s nonzero gives one plus and minuses on the affine hyperplane.
int routing(int addr,int slot){
    int line=addr/16,t=addr%16;
    if(!line||slot==line)return 1;
    return (t||!alt(line,slot))?0:-1;
}
void law(){
    for(int i=1;i<=h;i++)for(int j=1;j<=h;j++){
        int hist[9]{};
        for(int u=0;u<Q;u++)hist[4+3*routing(u,i)+routing(u,j)]++;
        for(int k=0;k<9;k++)assert(hist[k]==hist[8-k]);
    }
    for(int i=1;i<=h;i++)for(int j=0;j<10;j++){
        int diff=0;
        for(int y=0;y<Q;y++)for(int z=0;z<2;z++)
            diff+=((y>>j)&1)*(1-2*z)*routing(y,i);
        assert(!diff);
    }
}
int main(){
    static_assert(endian::native==endian::little);
    map<Word,int> ideal;
    for(int b=0;b<2;b++)for(int x=0;x<512;x++)if(b||x)
        ideal[word([&](int i){return (popcount(unsigned(x&i))+b)%2;})]++;
    ideal[word([](int){return true;})]+=511*128-512;
    for(int k=0;k<511;k++){
        ideal[word([&](int i){return i==k;})]-=128;
        ideal[word([&](int i){return i!=k;})]-=128;
    }
    assert(ideal.size()==2045);
    map<Word,map<unsigned,unsigned>> seen;
    int total=0;
    for(;;){
        unsigned char r[70];size_t got=fread(r,1,70,stdin);
        if(!got)break;
        assert(got==70);
        Word w{};memcpy(w.data(),r,64);
        assert(ideal.count(w)&&r[64]<2);
        u64 z=0;memcpy(&z,r+65,5);
        assert((z>>32)==1);
        // Decipher the two flipped marker banks.
        u64 mask=z^omni;unsigned a=mask%65536,b=mask>>16;
        unsigned id=max(a,b),part=(a?1:0)|(b?2:0);
        assert(!a||!b||a==b);
        int expected=(ideal.at(w)>0)^(part==3);
        assert(r[64]==expected);
        auto& flags=seen[w][id];
        assert(!(flags&(1u<<part)));
        flags|=1u<<part;
        if(!expected){
            int weight=0;
            for(auto u:w)weight+=popcount(u);
            assert(min(weight,n-weight)<=1);
        }
        total++;
    }
    assert(total==586115&&seen.size()==ideal.size());
    for(auto& [w,m]:seen){
        assert(m.at(0)==1&&m.size()==size_t(abs(ideal.at(w))));
        for(auto [u,k]:m)assert(k==(u?14:1));
    }
    vector<vector<int>> moments(n,vector<int>(n));
    for(auto& [w,mu]:ideal){
        vector<int> active;
        for(int i=0;i<n;i++)if(eval(w,i))active.push_back(i);
        for(int i:active)for(int j:active)moments[i][j]+=mu;
    }
    for(auto& a:moments)for(int x:a)assert(!x);
    law();
    cout<<"Parsed and reconstructed "<<total<<" gate records. Verified all signed products, alternate banks and 3x3 status histograms.\n";
    // Select only occurrences with both banks unflipped. Check their presence
    // and signs against the table read from disk.
    Word direct[9],fixed[2][9],scan[510];
    auto exists=[&](const Word&w,int sign){
        assert(seen.at(w).at(0)==1&&sign*ideal.at(w)>0);
    };
    for(int k=0;k<9;k++){
        direct[k]=word([&](int i){return i>>k&1;});
        fixed[0][k]=word([&](int i){return !(i>>k&1);});
        fixed[1][k]=(k==0)?word([](int i){return (i^(i>>1))&1;}):fixed[0][k];
        exists(direct[k],1);exists(fixed[0][k],1);exists(fixed[1][k],1);
    }
    for(int k=0;k<n-1;k++){
        scan[k]=word([&](int i){return bool(k%2)^(i==k);});
        exists(scan[k],-1);
    }
    int good=0,fast=0;
    using Path=array<u64,8>;
    for(int addr=0;addr<Q;addr++){
        int first=-1,opposite=-1;
        for(int c=h;c;c--)if(routing(addr,c)>0)first=c;else if(routing(addr,c)<0)opposite=c;
        assert(first>=1);
        set<Path> cert;
        set<int> partial,header;
        // To audit fixed A it suffices to inspect its projections onto blocks
        // 1, 2, the selected block and an inactive one (if there is one).
        int other=first==1?2:1;
        set<array<int,4>> fixedCert;
        for(int z=0;z<=1;z++)for(int i=0;i<=n;i++){
            auto ask=[&](int c,const Word&W,int wanted){
                return z^(i==n||(routing(addr,c)==wanted&&eval(W,i)));
            };
            int dx=0;
            for(int k=0;k<9;k++)dx|=(ask(first,direct[k],1)^z)<<k;
            assert(dx==i);
            if(opposite>0){
                int mix=0;
                for(int k=0;k<9;k++)mix|=(ask(opposite,direct[k],-1)^z)<<k;
                assert(mix==i);
                header.insert(mix+512*z);
            }
            int slots[4]={1,2,first,other};
            array<int,4> tuple{};
            for(int r=0;r<4;r++){
                int c=slots[r];
                for(int k=0;k<9;k++)tuple[r]|=ask(c,fixed[c==2][k],1)<<k;
            }
            fixedCert.insert(tuple);
            Path result{};
            for(int j=0;j<510;j++)if(ask(first,scan[j],1))result[j/64]|=1ULL<<(j%64);
            cert.insert(result);
            partial.insert(result[0]&1023);
            good++;
        }
        assert(fixedCert.size()==1024&&cert.size()==1024);
        assert(partial.size()==24&&header.size()==(opposite>0?1024:0));
        fast+=opposite>0?header.size():partial.size();
    }
    assert(good==1048576&&fast==87576);
    cout<<"Distinct decoder transcripts verified on "<<good<<" states. Depth-20 B policy: "<<fast<<" correct.\n";
}
