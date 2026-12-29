// A direct tree certificate for the improved B strategy, using only
// answers to actual numbered tests in the 36,925,256-column catalogue.
// Construct the trie in a first pass. A second pass sees only the trie,
// gate records, answer routine and the hidden state. No Python imports.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
using namespace std;

const int G=586115, N=1<<20, P=11+63*G, M=511;
using U=uint64_t;
const U MASK=(1ULL<<33)-1;
struct Gate {array<U,8> bits; int sign; U row;};
Gate gates[G];
int slot[1024];
int singles[2][511], dense[9], whole, marked[16];
int addr(int s){return s>>10;}
int pad(int s){return (s>>9)&1;}
int label(int s){return s&511;}
bool beta(int i,int j){
    bool a=false;
    for(int k=0;k<6;k++) a^=bool(((i>>k)&(j>>(k^1)))&1);
    return a;
}
int channel(int i,int j=0,bool dual=false){
    for(int c=1;c<64;c++)
        if(beta(i,c)&&beta(j,c)==dual)return c;
    throw 1;
}
void read_catalogue(){
    static_assert(endian::native==endian::little);
    int next=0;
    for(int y=0;y<1024;y++)slot[y]=(next<32 && popcount(unsigned(y))>=2)?next++:32;
    assert(next==32);
    array<U,8> ones;ones.fill(UINT64_MAX);ones[7]>>=1;
    map<array<U,8>,int*> expected;
    expected[ones]=&whole;
    for(int k=0;k<M;k++){
        array<U,8> e{};e[k/64]=U(1)<<(k%64);
        auto d=ones;d[k/64]^=e[k/64];
        expected[e]=&singles[0][k];expected[d]=&singles[1][k];
    }
    for(int j=0;j<9;j++){
        array<U,8> v{};
        for(int k=0;k<M;k++)if(k>>j&1)v[k/64]|=U(1)<<(k%64);
        expected[v]=&dense[j];
    }
    for(auto [k,p]:expected)*p=-1;
    for(int& k:marked)k=-1;
    auto co=ones;co[0]^=1;
    for(int u=0;u<G;u++){
        unsigned char rec[70];
        assert(fread(rec,1,70,stdin)==70);
        Gate& g=gates[u];
        memcpy(g.bits.data(),rec,64);
        g.sign=rec[64]?1:-1;
        memcpy(&g.row,rec+65,5);
        if(g.row==MASK&&expected.contains(g.bits)){
            int& n=*expected.at(g.bits);
            assert(n==-1);n=u;
        }
        if(g.sign==1&&g.bits==co)for(int r=0;r<16;r++)
            if(g.row==(MASK^(U(65537)<<r)))marked[r]=u;
    }
    assert(fgetc(stdin)==EOF);
    for(auto [k,p]:expected)assert(*p>=0);
    for(int r:marked)assert(r>=0);
    assert(gates[whole].sign==1);
    for(auto& family:singles)for(int q:family)assert(gates[q].sign==-1);
    for(int q:dense)assert(gates[q].sign==1);
}

int wire(int j,int q){
    assert(1<=j&&j<=63&&0<=q&&q<G);
    return 11+(j-1)*G+q;
}
int neg(int j,int x,int c){return wire(j,singles[c][x]);}
int positive(int i,int j){
    int c=channel(i,j,true);
    for(int q:marked){
        bool works=true;
        for(int u:{i,j})for(int t=0;t<2;t++)works&=bool((gates[q].row>>slot[16*u+t])&1);
        if(works)return wire(c,q);
    }
    throw 2;
}
// Test 0..9 reads an address bit. Test 10 reads the pad.
int answer(int s,int q){
    assert(0<=s&&s<N&&0<=q&&q<P);
    int y=addr(s),z=pad(s),x=label(s);
    if(q<10)return (y>>q)&1;
    if(q==10)return z;
    auto& g=gates[(q-11)%G];
    if(x==511)return z^((g.row>>slot[y])&1);
    int j=(q-11)/G+1;
    int i=y/16;
    int status=(i==0||i==j)?1:((y%16==0&&beta(i,j))?-1:0);
    return z^((status==-g.sign)&&((g.bits[x/64]>>(x%64))&1));
}
struct Vertex{
    int test=-1,guess=-1,visits=0;
    bool refine=false;
};
Vertex tree[2*N];
unsigned calls=0;
struct Run{
    int s,pos=1,d=0;
    int ask(int q){
        assert(d<20);
        auto& v=tree[pos];
        assert(v.guess<0&&(v.test<0||v.test==q));
        v.test=q;
        int b=answer(s,q);pos=pos*2+b;d++;calls++;
        return b;
    }
    void finish(bool refine=false){
        auto& v=tree[pos];
        assert(v.test<0);
        if(v.guess<0){v.guess=s;v.refine=refine;}
        assert(v.refine==refine);
        v.visits++;
    }
    void bits(int c){for(int t:dense)ask(wire(c,t));finish();}
    // A small branch may use all remaining tests to separate its rows.
    bool peel(int q,int majority){
        if(ask(q)==majority)return true;
        finish(true);return false;
    }
    void normal4(){
        int a=ask(neg(1,0,1));
        int b=a^ask(neg(2,1,1));
        int c=a^ask(neg(b?2:3,2,0));
        int x=2*b+c,majorGroup[]={3,0,2,1};
        int ch[]={3,3,2,1},L[]={3,3,0,1};
        int normal=a^(majorGroup[x]==0||majorGroup[x]==1);
        if(!peel(neg(ch[x],L[x],!x),normal^(!x)))return;
        for(int k=4;k<=11;k++)if(!peel(neg(max(1,majorGroup[x]),k,k%2),normal^(k%2)))return;
        finish();
    }
    void last4(){
        int a=ask(neg(1,0,1));
        int b=a^ask(neg(2,1,1));
        if(b){
            int u=ask(wire(channel(1,2,true),whole));
            int c=a^u;
            int j=c?1:2;
            if(ask(neg(j,2,0))!=u){bits(channel(3-j,j));return;}
            if(!peel(neg(j,c,0),u))return;
            for(int k=3;k<11;k++)if(!peel(neg(j,k,0),u))return;
            finish();
        }else{
            int t=ask(0);
            int v=ask(neg(3,2,!t))^a;
            if(!t&&v){bits(channel(3));return;}
            bool w=(!t||v);
            for(int k=3;k<12;k++){
                int c=!w&&k==3;
                if(!peel(neg(w?4:3,k,c),a^w^c))return;
            }
            finish();
        }
    }
    void two(int A){
        int B=A+1;
        int p=ask(positive(A,B)),a=ask(neg(A,1,1))^p;
        int j=a?A:B;
        if(ask(neg(j,2,0))!=p){bits(channel(a?B:A,j));return;}
        if(!a&&!peel(neg(j,3,1),1-p))return;
        if(!peel(neg(j,0,0),p))return;
        for(int k=4;k<11+a;k++)if(!peel(neg(j,k,0),p))return;
        finish();
    }
    void go(){
        int ht=0,i=0;
        for(int k=1;k<4;k++)ht|=ask(k)<<k;
        for(int k=2;k<6;k++)i|=ask(k+4)<<k;
        if(ht){
            ask(0);
            if(!i){normal4();return;}
            for(int k=0;k<2;k++)i|=ask(k+4)<<k;
            for(int k=0;k<10;k++)ask(neg(i,k,k%2));
            finish();return;
        }
        if(!i){last4();return;}
        i|=ask(5)<<1;
        two(i);
    }
};
int splitter(int u,int v){
    if(addr(u)!=addr(v))return countr_zero(unsigned(addr(u)^addr(v)));
    if(pad(u)!=pad(v))return 10;
    int x=min(label(u),label(v)),r=max(label(u),label(v));
    return neg(max(1,addr(u)/16),x,r==M);
}
void divide(int p,const vector<int>& S){
    assert(!S.empty()&&p<2*N);
    tree[p].guess=S.front();
    if(S.size()==1)return;
    assert(p<N);
    int q=splitter(S[0],S[1]);
    tree[p].test=q;tree[p].guess=-1;
    vector<int> part[2];
    for(int s:S)part[answer(s,q)].push_back(s);
    divide(2*p,part[0]);divide(2*p+1,part[1]);
}
int main(){
    read_catalogue();
    for(int s=0;s<N;s++)Run{s}.go();
    map<int,vector<int>> extras;
    for(int s=0;s<N;s++){
        int p=1;
        while(tree[p].test>=0)p=2*p+answer(s,tree[p].test);
        assert(tree[p].guess>=0);
        if(tree[p].refine&&tree[p].visits>1)extras[p].push_back(s);
    }
    for(auto&[p,S]:extras)divide(p,S);
    set<int> queries,used;
    int mx=0,correct=0,classes[4]{};
    map<int,int> histogram;
    map<int,int> leaves;
    map<int,set<int>> cells;
    // Fixed tree replay. The only inspection of s before a guess is via answer.
    for(int s=0;s<N;s++){
        int p=1,d=0;
        while(tree[p].test>=0){
            int q=tree[p].test;
            queries.insert(q);used.insert(p);
            p=2*p+answer(s,q);
            assert(++d<=20);
        }
        assert(tree[p].guess>=0);
        if(s==tree[p].guess){
            correct++;
            int y=addr(s);
            classes[label(s)==M?0:(y%16==0&&y?1:(!y||y/16==0?2:3))]++;
        }
        ++leaves[p];mx=max(mx,d);cells[p].insert(s/512);
    }
    set<int> occupied;
    for(auto [p,n]:leaves){
        histogram[n]++;
        if(n>1){
            assert(n>=499&&n<=501&&cells.at(p).size()==1);
            int u=*cells.at(p).begin();
            assert(occupied.insert(u).second);
            int y=u/2,j=max(1,y/16);
            assert(y/16==0||y%16!=0);
            for(int x=0;x<511;x++){
                int q=neg(j,x,0);
                assert(answer(512*u+x,q)==(1-(u&1)));
                assert(answer(512*u+(x+1)%511,q)==(u&1));
            }
        }
    }
    assert(occupied.size()==1922);
    cout<<"Full numbered-trie replay. States "<<N<<", queries used "<<queries.size()<<", occupied internal nodes "<<used.size()<<", depth "<<mx<<", correct "<<correct<<'\n';
    cout<<"Guesses by marker, easy principal, group 0 principal, other hard principal:";
    for(int x:classes)cout<<" "<<x;
    cout<<"\nLeaf occupancy (number of states -> leaves)\n";
    for(auto [n,c]:histogram)cout<<n<<" -> "<<c<<'\n';
    for(int b=20;b<519;b++){
        int z=0;
        for(auto [n,c]:histogram)z+=min(n,1+b-20)*c;
        assert(z==87732+1922*(b-20));
    }
    int last=0;for(auto [n,c]:histogram)last+=min(n,500)*c;
    assert(last==1046778);
    cout<<"One nontrivial leaf per hard (address,pad). Linear extension verified through depth 518. Depth 519 gives "<<last<<".\n";
    assert(mx==20&&correct==87732&&classes[0]==2048&&classes[1]==64386&&int(leaves.size())==correct);
}
