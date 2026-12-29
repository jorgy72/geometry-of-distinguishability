"""Exact volume constants for the three families. No numerical integration."""
from fractions import Fraction as F
from itertools import product,combinations
from math import factorial,comb,prod
from collections import Counter
def colors(b,r):
    return list(product(range(b),repeat=r))[1:]
def weight(b,x,y):
    if b==2:return int(x==y==1)
    if b==3:return int(x==2 and y>0)+int(x>0 and y==2)
    if b==4:return (x&1)*(y>>1)+(x>>1)*(y&1)
    raise ValueError()
def graph(b,r):
    U=colors(b,r)
    for i,x in enumerate(U):
        for j,y in enumerate(U[:i+1]):
            w=tuple(weight(b,a,t) for a,t in zip(x,y))
            if any(w):yield i,j,w
def det(x):
    if len(x)==1:return x[0][0]
    return sum((-1)**i*y[0]*det([v[1:]for h,v in enumerate(x) if h!=i])
               for i,y in enumerate(x)if y[0])
def constant(b,r,show=True):
    q=b**r-1
    m=factorial(r)*(2**r if b==4 else 1)
    E=list(graph(b,r))
    total=0
    for L in combinations(E,r):
        d=abs(det([w for i,j,w in L]))
        if d==0:continue
        h=Counter(v for i,j,w in L for v in (i,j))
        d*=prod(factorial(a)for a in h.values())
        e=sum(i==j for i,j,_ in L)
        assert d%(1<<e)==0
        total+=d>>e
    z=F(total,m*factorial(q+2*r))
    if show:print(b,r,'colors',q,'edges',len(E),'power',q+2*r,'num',total,'group',m,'C',z,flush=True)
    return z
def exact_diag(k):return 1+sum(comb(v,2)-(v+1)//2+1 for v in range(2,k+1))
if __name__=='__main__':
    assert [constant(b,1) for b in (2,3,4)]==[F(1,6),F(1,8),F(1,48)]
    assert constant(2,2)==F(13,10080)
    for b,r in [(3,2),(4,2),(2,3)]:constant(b,r)
    print('diagonal ranks',*(exact_diag(k) for k in range(1,16)))
