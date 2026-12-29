// Verify a relation for any list of 9- or 10-vertex graph masks.
// Input lines contain a graph and a signed integer multiplicity.
// Each query is counted by the four induced-subgraph formula.
#include <cassert>
#include <algorithm>
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <set>
#include <map>
#include <bit>
#include <stdint.h>
using namespace std;
using U=uint64_t;
using Z=mpz_class;
struct Query{int16_t v,c,a,b,l;};
int main(int argc,char**argv){
    assert(argc==2);
    int k=stoi(argv[1]);assert(k>=4&&k<=11);
    int n=1<<k;
    vector<Query> test;
    int d=0;
    for(int x=0;x<=k;x++)for(int y=x;x+y<=k;y++)for(int c=0;x+y+c<=k;c++){
        for(int p=0;p<n;p++)if(popcount(unsigned(p))==x+c)for(int q=0;q<n;q++)
            if(popcount(unsigned(q))==y+c&&popcount(unsigned(p&q))==c)
                test.push_back({int16_t(p|q),int16_t(p&q),int16_t(p&~q),int16_t(q&~p),int16_t(d)});
        d+=(x+c)*(y+c)-c+1;
        assert(d<32000);
    }
    vector<Z> check(d);
    U g;Z w,ok=0,fail=0;
    map<int,int> hist;
    set<U> types;
    int pos=0,neg=0;
    vector<int> f(d),e(n),adj(k),best(k+1),path(n);
    while(cin>>g>>w){
        assert(g<(U(1)<<(k*(k-1)/2))&&w&&types.insert(g).second);
        hist[popcount(g)]++;
        fill(adj.begin(),adj.end(),0);
        for(int i=0,r=0;i<k;i++)for(int j=0;j<i;j++,r++)if(g>>r&1){
            adj[i]|=1<<j;adj[j]|=1<<i;
        }
        fill(best.begin(),best.end(),0);
        for(int t=1;t<n;t++){
            int j=countr_zero(unsigned(t));
            e[t]=e[t&(t-1)]+popcount(unsigned(adj[j]&t));
            int v=popcount(unsigned(t));
            best[v]=max(best[v],e[t]);
        }
        fill(path.begin(),path.end(),0);path[n-1]=1;
        for(int t=n-1;t;t--)if(path[t]){
            int v=popcount(unsigned(t))-1;
            for(int u=t;u;u&=u-1){
                int j=t^(u&-u);
                if(e[j]==best[v])path[j]=1;
            }
        }
        if(w>0){assert(!path[0]);pos++;fail+=w;}
        else{assert(path[0]);neg++;ok-=w;}
        fill(f.begin(),f.end(),0);
        for(auto q:test){
            int x=e[q.v]+e[q.c]-e[q.a]-e[q.b];
            f[q.l+x]++;
        }
        for(int i=0;i<d;i++)if(f[i])
            mpz_addmul_ui(check[i].get_mpz_t(),w.get_mpz_t(),(unsigned)f[i]);
    }
    assert(cin.eof()&&fail==ok&&fail>0);
    for(auto& x:check)assert(x==0);
    cout<<"k "<<k<<" always perfect "<<neg<<" always fail "<<pos<<'\n';
    cout<<"multiplicity digits "<<ok.get_str().size()<<" total masks "<<types.size()<<'\n';
    cout<<"counts by edge stratum:";
    for(auto [m,v]:hist)cout<<" "<<m<<"="<<v;
    cout<<"\nALL "<<d<<" ROWS ZERO. OK"<<endl;
}
