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
using namespace std;
using U=unsigned;
int edge(int i,int j){
    if(i>j)swap(i,j);
    assert(i!=j);
    return j*(j-1)/2+i;
}
int n;
vector<U> classes(){
    // Orbit of each first unseen mask under adjacent vertex swaps.
    U limit=1u<<(n*(n-1)/2);
    vector<uint8_t> todo(limit,1);
    vector<U> a,queue;
    for(U i=0;i<limit;i++)if(todo[i]){
        a.push_back(i);queue.clear();queue.push_back(i);todo[i]=0;
        for(size_t p=0;p<queue.size();p++){
            U g=queue[p];
            for(int j=0;j<n-1;j++){
                U w=g;
                for(int t=0;t<n;t++)if(t!=j&&t!=j+1){
                    U x=edge(j,t),y=edge(j+1,t);
                    if(((g>>x)^(g>>y))&1)w^=(1u<<x)|(1u<<y);
                }
                if(todo[w]){todo[w]=0;queue.push_back(w);}
            }
        }
    }
    return a;
}
struct Weight{
    U support=0,doubled=0;
    Weight(int a,int b){
        for(int j=0;j<n;j++)for(int i=0;i<j;i++){
            int d=((a>>i)&(b>>j)&1)+((a>>j)&(b>>i)&1);
            if(d)support|=1u<<edge(i,j);
            if(d==2)doubled|=1u<<edge(i,j);
        }
    }
    int at(U g)const{return popcount(support&g)+popcount(doubled&g);}
};
int main(int argc,char**argv){
    for(int z=1;z<argc;z++){
        n=stoi(argv[z]);assert(n>=1&&n<=7);
        auto a=classes();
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
                int r[64]={};
                for(auto& w:v)r[w.at(g)]++;
                for(int j=0;j<=m;j++)cout<<r[j]<<" ";
                cout<<'\n';
            }
        }
        cout<<flush;
    }
}
