// GNU C++20. Exact coefficients of tr((D+zA)^ell), ell=1,...,16.
// Independent matrix recurrence on the 2048 configurations of an 11-vertex graph.
// With |field|<=7 the absolute row sum at |z|=1 is at most 110.
// 110^8 fits in signed 64 bits, 2048*110^16 fits in signed 128 bits.
#include <bit>
#include <cstdint>
#include <iostream>
#include <cassert>
#include <algorithm>
#include <string>
#include <array>
using namespace std;
using I=__int128_t;
using L=int64_t;
string digits(I x){
    if(x<0)return "-"+digits(-x);
    if(x<10)return string(1,char('0'+x));
    return digits(x/10)+char('0'+x%10);
}
const int n=11,N=1<<n;
int adj[11],pop[N],d[N];
L w[2][9][N];
I tr[17][17];
void go(int h){
    for(int i=0;i<N;i++){
        pop[i]=popcount(unsigned(i));
        int cut=0;
        for(int u=0;u<n;u++)if(i>>u&1)cut+=popcount(unsigned(adj[u]&~i));
        d[i]=22-2*cut+h*(11-2*pop[i]);
    }
    for(auto &a:tr)fill_n(a,17,I(0));
    for(int root=0;root<N;root++){
        // w[a%2][j][s] is coefficient z^j from root to root xor s after a steps.
        fill_n(w[0][0],N,0);w[0][0][0]=1;
        for(int a=1;a<=8;a++){
            auto& x=w[(a-1)&1];auto& y=w[a&1];
            for(int j=0;j<=a;j++){
                if(j<a)for(int s=0;s<N;s++)y[j][s]=d[s^root]*x[j][s];
                else fill_n(y[j],N,0);
                if(j>0)for(int b=1;b<N;b*=2){
                    for(int s=0;s<N;s++)y[j][s]+=x[j-1][s^b];
                }
            }
            for(int s=0;s<N;s++)for(int j=pop[s];j<=a;j+=2){
                I c=y[j][s];
                for(int k=pop[s];k<=j;k+=2)tr[2*a][j+k]+=c*y[k][s]*(1+(k<j));
                for(int k=pop[s];k<a;k+=2)tr[2*a-1][j+k]+=c*x[k][s];
            }
        }
    }
    for(int i=1;i<=16;i++){
        cout<<h<<' '<<i;
        for(int j=0;j<=i;j+=2)cout<<' '<<digits(tr[i][j]);
        cout<<'\n';
    }
    cout<<flush;
}
int main(){
    int u,v;
    for(int i=0;i<22;i++){cin>>u>>v;assert(u>=0&&u<v&&v<n);adj[u]|=1<<v;adj[v]|=1<<u;}
    for(int a:adj)assert(popcount(unsigned(a))==4);
    for(int h=0;h<=7;h++)go(h);
}
