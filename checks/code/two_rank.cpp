// Lower bounds for two-test laws on unlabeled graph mixtures.
// Input is a sorted list of representative masks with least graph bit order.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <vector>
#include <map>
#include <random>
#include <set>
#include <string>
#include <numeric>
using namespace std;
using L=int64_t;
using U=unsigned;
constexpr int p=65521;
int power(int a,int b){
    L r=1;
    while(b){if(b&1)r=r*a%p;a=L(a)*a%p;b>>=1;}
    return int(r);
}
struct Rank{
    int n,r=0;
    vector<vector<int>> piv;
    Rank(int n):n(n),piv(n){}
    bool add(const vector<int>& in){
        vector<L> q(in.begin(),in.end());
        for(int i=0;i<n;i++){
            int v=int(q[i]%p);
            if(v<0)v+=p;
            if(!v)continue;
            if(piv[i].empty()){
                auto &e=piv[i];e.resize(n);
                L w=power(v,p-2);
                for(int t=i;t<n;t++)e[t]=(q[t]%p+p)*w%p;
                assert(e[i]==1);
                r++;
                return true;
            }
            auto &e=piv[i];
            for(int j=i+1;j<n;j++)q[j]-=L(v)*e[j];
        }
        return false;
    }
};
int k,N,n;
struct Triple{U a,b,c;};
U f(const Triple& t,int mask){
    U x=0;
    if(mask&1)x|=t.a;
    if(mask&2)x|=t.b;
    if(mask&4)x|=t.c;
    if(mask&8)x|=(N-1)^(t.a|t.b|t.c);
    return x;
}
struct Spec{int x,y,u,v;};
struct Record{U d,e,a,b;};
Record role(U a,U b){return {a|b,a&b,a&~b,b&~a};}
int score(Record r,const vector<int>& w){return w[r.d]+w[r.e]-w[r.a]-w[r.b];}
int main(int argc,char**argv){
    assert(argc>1);k=stoi(argv[1]);assert(k<=7);
    N=1<<k;
    vector<U> rep;
    U g;
    while(cin>>g)rep.push_back(g);
    n=rep.size();
    constexpr int totals[]={1,1,2,4,11,34,156,1044};
    assert(n==totals[k]);
    vector<vector<int>> h(n,vector<int>(N));
    for(int i=0;i<n;i++){
        U G=rep[i];
        for(int j=0;j<k;j++)for(int l=0;l<j;l++)if(G>>(j*(j-1)/2+l)&1)
            for(U b=0;b<U(N);b++)if(b>>j&b>>l&1)h[i][b]++;
    }
    Rank rank(n);
    string allowed=argv[2];
    string mode=argv[3];
    vector<int> roles;
    for(char c:allowed)roles.push_back(stoi(string(1,c),nullptr,16));
    vector<string> bag;
    if(mode=="read"){
        for(int i=4;i<argc;i++)bag.push_back(argv[i]);
    }else{
        vector<int> t(k,0);
        while(1){
            string s;
            for(int i:t)s+=allowed[i];
            bag.push_back(s);
            int a=k-1;
            while(a>=0&&t[a]+1==int(allowed.size()))a--;
            if(a<0)break;
            t[a]++;
            for(int j=a+1;j<k;j++)t[j]=t[a];
        }
        mt19937 rng(20269);
        shuffle(bag.begin(),bag.end(),rng);
    }
    int shapes=0,nhit=0,nrows=0;
    for(auto token:bag){
        if(rank.r==n)break;
        if(mode!="read"&&shapes>=stoi(mode))break;
        assert(int(token.size())==k);
        sort(token.begin(),token.end());
        vector<pair<Record,Record>> q;
        do{
            U z[4]={};
            for(int i=0;i<k;i++){
                unsigned code=stoi(string(1,token[i]),nullptr,16);
                for(int u=0;u<4;u++)if(code>>u&1)z[u]|=1u<<i;
            }
            q.push_back({role(z[0],z[1]),role(z[2],z[3])});
        }while(next_permutation(token.begin(),token.end()));
        if(q.size()<7&&mode!="read")continue;
        map<int,vector<int>>a;
        for(int i=0;i<n;i++){
            int local[64*64]={};
            for(auto[u,z]:q)local[64*score(u,h[i])+score(z,h[i])]++;
            for(int v1=0;v1<64*64;v1++)if(local[v1]){
                auto& col=a[v1];if(col.empty())col.resize(n);
                col[i]=local[v1];
            }
        }
        shapes++;
        int r0=rank.r;
        for(auto& [_,col]:a)if(rank.r<n){nrows++;rank.add(col);}
        if(rank.r!=r0){cout<<token<<" "<<rank.r<<" "<<shapes<<endl;nhit++;}
    }
    cout<<"k "<<k<<" family "<<allowed<<" shapes "<<shapes<<" useful "<<nhit<<" rows "<<nrows<<" rank "<<rank.r<<" / "<<n<<endl;
}
