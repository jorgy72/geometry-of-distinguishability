// Rational row rank by exact elimination and row gcd normalization.
// Also test equality of sums of small multisets using a homomorphic image.
// Failure of an injectivity check would not prove a collision.
#include <cassert>
#include <gmpxx.h>
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <numeric>
#include <vector>
using namespace std;
using Z=mpz_class;
using Vec=vector<Z>;
using U=uint64_t;
int rank_over_Q(vector<Vec>& a){
    int r=0, m=a.size(), n=a[0].size();
    for(int j=0;j<n&&r<m;++j){
        int u=r;
        while(u<m&&!a[u][j])++u;
        if(u==m)continue;
        for(int i=u+1;i<m;++i)
            if(a[i][j]!=0&&abs(a[i][j])<abs(a[u][j]))u=i;
        swap(a[u],a[r]);
        for(int i=r+1;i<m;++i)if(a[i][j]!=0){
            Z p=a[r][j],q=a[i][j],d,h=0;
            mpz_gcd(d.get_mpz_t(),p.get_mpz_t(),q.get_mpz_t());
            p/=d;q/=d;
            for(int k=j;k<n;k++){
                a[i][k]=p*a[i][k]-q*a[r][k];
                if(h!=1)mpz_gcd(h.get_mpz_t(),h.get_mpz_t(),a[i][k].get_mpz_t());
            }
            assert(a[i][j]==0);
            if(h>1)for(int k=j+1;k<n;k++)a[i][k]/=h;
        }
        r++;
    }
    return r;
}
U mix(U x){
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
void collect(const vector<U>& key,int start,int count,U partial,vector<U>& out){
    if(!count){out.push_back(partial);return;}
    for(int i=start;i<(int)key.size();i++)collect(key,i,count-1,partial+key[i],out);
}
void check(const vector<U>& a,int t){
    size_t n=a.size(), sz=1;
    for(int j=1;j<=t;j++)sz=sz*(n+j-1)/j;
    vector<U> b;b.reserve(sz);
    collect(a,0,t,0,b);
    assert(b.size()==sz);
    sort(b.begin(),b.end());
    bool distinct=adjacent_find(b.begin(),b.end())==b.end();
    cout<<"multisets "<<n<<" choose "<<t<<" with repeats = "<<sz<<" distinct "<<distinct<<endl;
    assert(distinct);
}
int main(int argc,char** argv){
    assert(argc>=2&&argc<=4);
    ifstream in(argv[1]);int m,n;
    if(!(in>>m>>n))return 1;
    vector<Vec> a(m,Vec(n));
    vector<U> key(n);
    for(int i=0;i<m;i++)for(int j=0;j<n;j++){
        if(!(in>>a[i][j]))return 2;
        key[j]+=a[i][j].get_ui()*mix(i);
    }
    cout<<argv[1]<<" dimension "<<m<<" by "<<n<<endl;
    if(argc==2)cout<<"rank "<<rank_over_Q(a)<<endl;
    else if(argc==3)check(key,stoi(argv[2]));
    else{
        ifstream g(argv[3]);
        vector<int> bucket(n);
        for(int j=0;j<n;j++)if(!(g>>bucket[j]))return 3;
        int maxe=*max_element(bucket.begin(),bucket.end());
        for(int e=0;2*e<=maxe;e++){
            vector<U> block;
            for(int i=0;i<n;i++)if(bucket[i]==e)block.push_back(key[i]);
            check(block,stoi(argv[2]));
        }
    }
}
