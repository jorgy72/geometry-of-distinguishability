// All pairs of ordinary induced-edge counts under the same hidden relabeling.
// Feed signed integer weights, positive on one law, negative on another.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>
#include <bit>
#include <cstdint>
#include <cassert>
#include <map>
#include <array>
using namespace std;
using U=uint64_t;
using Z=mpz_class;
struct Role{unsigned short u,v;};
constexpr int M=64*64;
int main(int argc,char**argv){
    assert(argc==2);
    int k=stoi(argv[1]);assert(k>=1&&k<=11);
    int n=1<<k;
    vector<vector<unsigned char>> blocks;
    vector<Z> weight;
    U g;Z w,s=0,d=0;
    while(cin>>g>>w){
        assert(g<(U(1)<<(k*(k-1)/2)));
        vector<unsigned char> h(n,0);
        for(int j=0,t=0;j<k;j++)for(int i=0;i<j;i++,t++)if(g>>t&1){
            for(int b=0;b<n;b++)if(b>>i&b>>j&1)++h[b];
        }
        blocks.push_back(h);weight.push_back(w);s+=w;if(w>0)d+=w;
    }
    assert(cin.eof()&&s==0&&d>0);
    cout<<d<<'\n';
    map<array<int,3>,vector<Role>> fam;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        int a=popcount(unsigned(i)),b=popcount(unsigned(j)),c=popcount(unsigned(i&j));
        if(a<=b)fam[{a,b,c}].push_back({(unsigned short)i,(unsigned short)j});
    }
    for(auto&[t,v]:fam){
        auto[a,b,c]=t;
        vector<Z> ans(M);
        int cnt[M]={};
        for(int i=0;i<(int)weight.size();i++){
            auto& h=blocks[i];
            for(auto[u,z]:v)cnt[h[u]*64+h[z]]++;
            for(int j=0;j<M;j++)if(cnt[j]){
                mpz_addmul_ui(ans[j].get_mpz_t(),weight[i].get_mpz_t(),cnt[j]);
                cnt[j]=0;
            }
        }
        cout<<"q "<<a<<" "<<b<<" "<<c<<" "<<v.size()<<'\n';
        for(int j=0;j<M;j++)if(ans[j]!=0)cout<<j/64<<" "<<j%64<<" "<<ans[j]<<'\n';
    }
}
