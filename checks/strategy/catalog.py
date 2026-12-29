"""Binary catalog construction. Python 3.10+, standard library, no files needed."""
from itertools import combinations
from collections import Counter
from math import comb


def parity(x):
    return x.bit_count() % 2


def tags(m):
    assert m >= 2 and m % 2 == 0
    return [0]+[1<<i for i in range(m)]+[(1<<m)-1]


def rows(m,d):
    """None is the null world. The two polarities of a context are consecutive."""
    return [None]+[(u,v,c) for v in range(1<<d) for u in range(1<<m)
                   if v or u for c in (0,1)]


def features(d,s):
    # Every nonempty squarefree monomial of degree at most s.
    assert d>=1 and 1<=s<=d
    terms=[a for a in range(1,1<<d) if a.bit_count()<=s]
    return [sum(1<<i for i,a in enumerate(terms) if a&v==a)
            for v in range(1<<d)]


def probes(m,z):
    assert z[0]==0
    n=max(z).bit_length()
    return [(a,b) for b in range(1<<n) for a in tags(m)]


def observation(w,p,m,z,switch):
    if w is None:
        return 0
    u,v,c=w
    a,b=p
    return c ^ parity(u&a) ^ parity(z[v]&b) ^ int(switch and v!=0 and a==(1<<m)-1)


def masks(m,z,switch):
    d=len(z).bit_length()-1
    assert 1<<d==len(z)
    W=rows(m,d)[1:]
    return [sum(observation(w,p,m,z,switch)<<i for i,w in enumerate(W))
            for p in probes(m,z)]


def transpose(A,n):
    return [sum(((x>>i)&1)<<j for j,x in enumerate(A)) for i in range(n)]


def census(A,r):
    """All sets of r distinct probes. Return distribution of remaining alternatives."""
    out=Counter()
    for ps in combinations(A,r):
        hit=0
        for col in ps:
            hit |= col
        out[hit.bit_count()] += 1
    n=A[0].bit_count()*2
    return {n-h:k for h,k in sorted(out.items(),reverse=True)}


def xor_moments(A,B,n,t):
    """Compare all labeled Walsh moments through t. A, B = binary vectors of length n."""
    assert len(A)==len(B)
    count=0
    for j in range(1,t+1):
        for I in combinations(range(len(A)),j):
            x=y=0
            for i in I:
                x ^= A[i]
                y ^= B[i]
            assert x.bit_count()==y.bit_count(),(I,x,y)
            count+=1
    return count


def predicted(m,d,s,r,switch):
    if not r:
        return (1<<(m+d+1))-2
    if switch and r>=m+2:
        return 0
    z=min(r-1,(d+s-1)//s)
    return (1<<max(0,m+1-r+z+max(0,d-s*z)))-1


def elementary(m,d,s,cap=1_500_000):
    z=features(d,s)
    P=probes(m,z)
    W=rows(m,d)
    n=len(W)-1
    A,B=[masks(m,z,t) for t in [False,True]]
    assert len(A)==len(set(A))==len(set(B))==len(P)
    X,Y=transpose(A,n),transpose(B,n)
    assert len(set(X+[0]))==len(set(Y+[0]))==len(W)
    rowlevel=min(2**(s+1)-2,len(X))
    while comb(n,rowlevel)>cap or rowlevel>5:
        rowlevel-=1
    collevel=m+1
    while comb(len(P),collevel)>cap:
        collevel-=1
    print('catalog',m,d,s,'worlds',n+1,'probes',len(P))
    print('  moments on states to',rowlevel,'tested',xor_moments(X,Y,len(P),rowlevel))
    print('  moments on tests to',collevel,'tested',xor_moments(A,B,n,collevel))
    # Shared basis of m+d+1 probes. Counts alternatives with zero response.
    addr=[(0,0)]+[(1<<i,0) for i in range(m)]
    terms=[a for a in range(1,1<<d) if a.bit_count()<=s]
    addr.extend((0,1<<terms.index(1<<i)) for i in range(d))
    for cols in (A,B):
        assert len(set([0]+transpose([cols[P.index(p)] for p in addr],n)))==n+1
    assert (n+1-1).bit_length()==len(addr)
    assert A[:m+2]!=B[:m+2]
    for r in range(m+2+(d+s-1)//s):
        if comb(len(P),r)>cap:
            break
        a,b=[census(C,r) for C in (A,B)]
        assert min(a)==predicted(m,d,s,r,False) and min(b)==predicted(m,d,s,r,True)
        if r<=m+1:
            assert a==b
        print('  r',r,'sets',comb(len(P),r),'min misses',min(a),min(b),
              'successes',a.get(0,0),b.get(0,0))
    print('  predicted costs',m+1+(d+s-1)//s,m+2,'full ID',len(addr))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions.')
    for args in [(2,1,1),(2,2,1),(2,3,1),(2,4,1),(2,2,2),(2,3,2),(4,2,1),(4,3,1)]:
        elementary(*args)
