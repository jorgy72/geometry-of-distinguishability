// Independent verifier. For each ordered pair of Boolean roles use
// e(P union Q)+e(P intersect Q)-e(P minus Q)-e(Q minus P).
// No masks for edges crossing a color pair are used in this implementation.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <vector>
#include <set>
#include <numeric>
using namespace std;
using U=uint64_t;
using L=int64_t;
const int k=9,N=1<<k,W=2435;
struct Query{
    int16_t all,common,first,second,row;
};
U mix(U x){
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
using Table=array<L,W>;
struct Range{
    int count=0;
    L lo=INT64_MAX,hi=INT64_MIN;
    void add(L x){lo=min(lo,x);hi=max(hi,x);count++;}
};
int main(int argc,char**argv){
    // First supply 37 rows of W signed integer coefficients. Then give
    // graph mask, number of edges, number of perfect orders, one per row.
    bool global=argc==2&&string(argv[1])=="--global";
    vector<Table> coeff(37);
    for(auto& a:coeff){
        L norm=0;
        for(auto& x:a){
            if(!(cin>>x))return 1;
            assert(x>=-1000000000000000LL&&x<=1000000000000000LL);
            norm+=abs(x);
        }
        assert(norm<INT64_MAX/7560);
    }
    vector<Query> tests;
    int pos=0;
    for(int a=0;a<=k;a++)for(int b=a;b<=k-a;b++)for(int c=0;c<=k-a-b;c++){
        int ct=0;
        for(int p=0;p<N;p++)for(int q=0;q<N;q++)if(
            popcount(unsigned(p&~q))==a&&popcount(unsigned(q&~p))==b&&popcount(unsigned(p&q))==c){
            tests.push_back({int16_t(p|q),int16_t(p&q),int16_t(p&~q),int16_t(q&~p),int16_t(pos)});
            ct++;
        }
        assert(ct>0&&ct<=7560);
        pos+=(a+c)*(b+c)-c+1;
    }
    assert(pos==W);
    int m,ord;
    U g;
    array<Range,37> yes{},no{};
    set<U> seen;
    int collision=0,all=0;
    while(cin>>g>>m>>ord){
        assert(popcount(g)==m&&g<(U(1)<<36));
        int best[10]={},ways[N]={},e[N]={};
        int adj[k]={};
        for(int j=0,h=0;j<k;j++)for(int i=0;i<j;i++,h++)
            if((g>>h)&1){adj[i]|=1<<j;adj[j]|=1<<i;}
        for(int t=1;t<N;t++){
            int x=t&-t;
            int v=e[t^x]+popcount(unsigned(adj[countr_zero(unsigned(x))]&t));
            e[t]=v;
            int count=popcount(unsigned(t));
            best[count]=max(best[count],v);
        }
        ways[N-1]=1;
        for(int t=N-1;t;t--)if(ways[t]){
            int w=best[popcount(unsigned(t))-1];
            for(int z=t;z;z&=z-1){
                int y=t^(z&-z);
                if(e[y]==w)ways[y]+=ways[t];
            }
        }
        assert(ways[0]==ord);
        L score=0;
        const L* a=coeff[m].data();
        int freq[W]={};
        for(auto t:tests){
            int w=e[t.all]+e[t.common]-e[t.first]-e[t.second];
            ++freq[t.row+w];
        }
        U code=0;
        for(int i=0;i<W;i++){
            score+=a[i]*freq[i];
            code+=mix(i)*U(freq[i]);
        }
        if(!seen.insert(code).second)collision++;
        if(global||(m>=7&&m<=30))assert(ord?score<0:score>0);
        else assert(ord!=0);
        (ord?yes:no)[m].add(score);all++;
    }
    for(int i=0;i<=36;i++){
        cout<<i<<" "<<yes[i].count<<" "<<no[i].count<<" "<<yes[i].hi;
        if(no[i].count)cout<<" "<<no[i].lo;
        cout<<endl;
    }
    cout<<"Total "<<all<<" distinct sums "<<seen.size()<<" repeats "<<collision<<endl;
    assert(all==274668 && collision==0 && seen.size()==274668);
    int failures=0;
    for(auto row:no) failures+=row.count;
    assert(failures==6139);
    assert(cin.eof());
}
