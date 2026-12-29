// Independent bottom-up evaluation. No generated files or Python tables.
// Iterate every depth. Use explicit vectors of groups to derive gate splits.
// Memory is below 32 MiB. All counts fit signed 32-bit integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
using namespace std;
const int STATES=390; // 65*2*3
using Row=array<int,STATES>;
int cap(int d){return 1<<min(23,d);}
struct Group{ int z; bool special;};
struct State{
    int n=0,swap=0,w=-1; // n total ordinary, swap ones among ordinary
    void add(Group h){
        if(h.special){assert(w==-1);w=h.z;}
        else {++n;swap+=h.z;}
    }
    int id()const{return n*6+3*swap+w+1;}
    int size()const{return n+(w>=0);}
    bool valid()const{return swap<=n&&size()<=64;}
};
vector<State> states;
struct Split{
    int left,right,reg,all;
};
vector<Split> rules[STATES];
Split zonly[STATES];
void init(){
    for(int n=0;n<=64;n++)for(int r=0;r<=1;r++)for(int w=-1;w<=1;w++){
        State s{n,r,w};
        if(!s.valid())continue;
        states.push_back(s);
        vector<Group> X;
        if(w>=0)X.push_back({w,true});
        for(int i=0;i<n;i++)X.push_back({int(i<r),false});
        int id=s.id();
        State dz[2];
        for(auto x:X)dz[x.z].add(x);
        zonly[id]={dz[0].id(),dz[1].id(),0,0};
        rules[id].push_back(zonly[id]);
        // Any cut of the groups is permitted. Assign group zero to the right.
        for(int u=0;u<=r;u++)for(int i=0;i<=n-r;i++){
            State l{i+u,u,-1},v{n-i-u,r-u,w};
            rules[id].push_back({l.id(),v.id(),0,0});
        }
        // Select one ordinary group of either pad type, or one outside.
        for(int j:{-1,0,1})for(int c:{0,1}){
            State child[2];int e=0,f=0;
            for(auto g:X){
                bool touches=g.special||(!e&&g.z==j);
                if(touches)(g.special?f:e)++;
                child[g.z^(touches&&c)].add(g);
            }
            if(j!=-1&&!e)continue;
            rules[id].push_back({child[0].id(),child[1].id(),e,f});
        }
    }
}
Row bare[521],cube[521][5],pending[521][5][2];
int same[521][65];
int one_tag[521][7][2],guard[521][7][5][2];

void fill_fixed(bool last){
    for(int d=0;d<=519;d++){
        if(last)for(int n=1;n<=64;n++){
            int v=1;
            if(d){
                auto& p=same[d-1];
                v=max(p[n]+1,p[n-1]+min(511,1+p[1]));
                for(int i=1;2*i<=n;i++)v=max(v,p[i]+p[n-i]);
            }
            same[d][n]=min({cap(d),511*n,v});
        }
        for(auto s:states){
            if(last&&s.w!=-1)continue;
            int id=s.id(),v=int(s.size()>0);
            if(d)for(auto q:rules[id])
                v=max(v,bare[d-1][q.left]+bare[d-1][q.right]+q.reg+q.all);
            if(last&&!s.swap)v=same[d][s.n];
            if(last&&s.swap&&s.n==1)v=min(510,same[d][1]);
            bare[d][id]=min(v,cap(d));
            cube[d][0][id]=bare[d][id];
            for(int k=1;k<5;k++)cube[d][k][id]=!d?int(s.size()>0):2*cube[d-1][k-1][id];
            for(int k=0;k<5;k++)for(int r:{0,1}){
                int& h=pending[d][k][r][id];
                if(!k||!s.n){h=cube[d][k][s.w+1];continue;}
                if(!d){h=(!r||s.w!=-1);continue;}
                if(k==1&&s.w<0&&!r){h=bare[d][id];continue;}
                int split=pending[d-1][k-1][r][id]+cube[d-1][k-1][id];
                if(k>1&&(!r||!s.swap||s.swap==s.n)){h=split;continue;}
                auto z=zonly[id];
                const Row& tail=pending[d-1][k][r];
                const Row& paid=pending[d-1][k][0];
                // A genuine z query resolves the obligation. For negative
                // tests the previous value of r is inherited by both sons.
                int best=max(split,paid[z.left]+paid[z.right]);
                for(auto q:rules[id]){
                    if(s.w==-1&&q.all)throw 1;
                    int cost=q.all*(1<<k)+q.reg*((1<<k)-1);
                    best=max(best,tail[q.left]+tail[q.right]+cost);
                }
                h=min(cap(d),best);
            }
        }
    }
}
int run(int m,bool last){
    // m is a budget offset. The table always has 511 principal labels.
    for(int k=0;k<=6;k++)for(int w:{0,1}){
        int n=(1<<k)-w;
        int b=m+1+k;
        int& v=one_tag[b][k][w];v=0;
        if(last){
            // Homogeneous hidden-pad bound on a prescribed full tag.
            if(n){
                int G=1;
                for(int j=0;j<b;j++)G+=min(n,cap(j));
                v=2*G;
            }
        }else{
            if(k)v=one_tag[b-1][k-1][w]+one_tag[b-1][k-1][0];
            for(int e=0;e<=min(1,n);e++)for(int c=0;c<=1;c++){
                State S{n,c*e,w?c:-1};
                v=max(v,2*(e+w+bare[b-1][S.id()]));
            }
        }
        for(int l=0;l<=4;l++){
            int d=b+l,t=1<<l;
            int& u=guard[d][k][l][w];
            if(last&&(!l||!n)){u=0;continue;}
            if(last&&l==1){u=2*same[d-1][n];continue;}
            if(!l){u=2*w*(d+1);continue;}
            if(!n){u=t*v;continue;}
            int wild=last?0:w;
            int T=guard[d-1][k][l-1][w]+(t/2)*v;
            int I=k?guard[d-1][k-1][l][0]+guard[d-1][k-1][l][w]:0;
            int z=2*pending[d-1][l][0][State{n,0,wild-1}.id()];
            u=max({T,I,z});
            for(int e=0;e<=min(1,n);e++)for(int c=0;c<=1;c++){
                State S{n,c*e,wild?c:-1};
                int v=2*(pending[d-1][l][1][S.id()]+e*(t-1)+wild*t);
                u=max(u,v);
            }
        }
    }
    return guard[m+11][6][4][1]+66434+(last?16*1022:0);
}
int main(){
    init();fill_fixed(false);
    cout<<"Bottom-up check, "<<states.size()<<" group states per layer.\n";
    for(int m=6;m<=508;m++){
        int v=run(m,false);
        assert(v==87732+1922*(m-9));
        if(m<=9||m>=507)cout<<"Budget "<<m+11<<" upper "<<v<<'\n';
    }
    cout<<"Depth 20 certificate by remaining bits k,l including group zero\n";
    for(int k=0;k<=6;k++){
        for(int l=0;l<=4;l++)cout<<guard[10+k+l][k][l][1]<<" ";
        cout<<'\n';
    }
    fill_fixed(true);
    int last=run(508,true);
    cout<<"Budget 519, refined upper "<<last<<", unavoidable losses "<<1048576-last<<'\n';
    assert(last==1046778);
}
