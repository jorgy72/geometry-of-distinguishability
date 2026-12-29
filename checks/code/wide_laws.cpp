// The linear dimension of all single bilinear score laws on k unlabeled vertices.
// Compile as C++20. Writes, for each k supplied, the representative list and
// one histogram per triple of absolute role counts (including absent labels).
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <vector>
#include <map>
#include <numeric>
#include <set>
using namespace std;
// Enumerate by adding a minimum-degree vertex. Canonicalize within sorted
// degree cells. Use the least integer code among such orderings.
using U=uint64_t;
int n;
int edge(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
int bit(U mask,int i,int j){return i!=j?int((mask>>edge(i,j))&1):0;}
using Row=array<int,10>;
U canonical(U mask,int k){
    Row p{},d{};
    for(int i=0;i<k;i++){
        p[i]=i;
        for(int j=0;j<k;j++)d[i]+=bit(mask,i,j);
    }
    for(int i=0;i<k-1;i++)if(d[i]<d[k-1])return ~U(0);
    for(int i=1;i<k;i++)for(int j=i;j>0&&d[p[j]]<d[p[j-1]];--j)swap(p[j],p[j-1]);
    Row b{};int t=0;
    for(int i=1;i<=k;i++)if(i==k||d[p[i]]>d[p[i-1]])b[++t]=i;
    U best=~U(0);
    while(1){
        U v=0;
        for(int j=1;j<k;++j)for(int i=0;i<j;++i)
            if(bit(mask,p[i],p[j]))v|=U(1)<<edge(i,j);
        best=min(v,best);
        int i=0;
        for(;i<t;++i)if(next_permutation(p.begin()+b[i],p.begin()+b[i+1]))break;
        if(i==t)break;
    }
    return best;
}
vector<U> classes(){
    vector<U> v={0};
    constexpr int size[]={1,1,2,4,11,34,156,1044,12346,274668};
    for(int k=2;k<=n;k++){
        set<U> next;
        for(U g:v)for(U mask=0;mask<(1u<<(k-1));mask++){
            U m=canonical(g|(mask<<edge(0,k-1)),k);
            if(m!=~U(0))next.insert(m);
        }
        v.assign(next.begin(),next.end());
        assert((int)v.size()==size[k]);
    }
    return v;
}
struct Weight{
    U support=0,doubled=0;
    Weight(int a,int b){
        for(int j=0;j<n;j++)for(int i=0;i<j;i++){
            int d=((a>>i)&(b>>j)&1)+((a>>j)&(b>>i)&1);
            if(d)support|=U(1)<<edge(i,j);
            if(d==2)doubled|=U(1)<<edge(i,j);
        }
    }
    int at(U g)const{return popcount(support&g)+popcount(doubled&g);}
};
// The --classes option emits graph masks and a DP count of perfect permutations.
// The --list option accepts just a list of masks; no orbit enumeration needed.
int perfect(U g){
    int h[512]={}, best[10]={}, orders[512]={1};
    U N[9]={};
    for(int j=0;j<n;j++)for(int i=0;i<j;i++)if(bit(g,i,j)){N[i]|=1u<<j;N[j]|=1u<<i;}
    for(int S=1;S<(1<<n);S++){
        int i=countr_zero(unsigned(S));
        h[S]=h[S&(S-1)]+popcount(S&N[i]);
        int t=popcount(unsigned(S));
        best[t]=max(best[t],h[S]);
    }
    for(int S=1;S<1<<n;S++)if(best[popcount(unsigned(S))]==h[S])
        for(int x=S;x;x&=x-1)orders[S]+=orders[S^(x&-x)];
    return orders[(1<<n)-1];
}
int main(int argc,char**argv){
    int first=1;
    bool diag=argc>1&&string(argv[1])=="--classes";
    bool input=argc>1&&string(argv[1])=="--list";
    if(diag||input)first++;
    for(int z=first;z<argc;z++){
        n=stoi(argv[z]);assert(n>=1&&n<=9);
        vector<U> a;
        if(input){
            U m;while(cin>>m){assert(m<(U(1)<<(n*(n-1)/2)));a.push_back(m);}
        }else a=classes();
        if(diag){for(U m:a)cout<<m<<" "<<popcount(m)<<" "<<perfect(m)<<"\n"; continue;}
        cout<<"k "<<n<<" "<<a.size()<<'\n';
        for(auto i:a)cout<<i<<" ";
        cout<<'\n';
        map<array<int,3>,vector<Weight>> fam;
        for(int p=0;p<1<<n;p++)for(int q=0;q<1<<n;q++){
            int x=popcount(U(p&~q)),y=popcount(U(q&~p)),i=popcount(U(p&q));
            if(x>y)continue;
            fam[{x,y,i}].emplace_back(p,q);
        }
        for(auto& [t,v]:fam){
            auto [x,y,c]=t;int m=(x+c)*(y+c)-c;
            cout<<"q "<<x<<" "<<y<<" "<<c<<" "<<v.size()<<" "<<m<<'\n';
            for(auto g:a){
                int r[80]={};
                for(auto& w:v)r[w.at(g)]++;
                for(int j=0;j<=m;j++)cout<<r[j]<<" ";
                cout<<'\n';
            }
        }
        cout<<flush;
    }
}
