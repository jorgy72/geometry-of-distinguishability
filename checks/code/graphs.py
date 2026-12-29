"""Exact independent graph checks. Graph6 here assumes 2<=n<=62.
Ordinary Python integers and literal edge lists. No spectral numerics.
"""
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import factorial
def decode(code,flip=0):
    n=ord(code[0])-63;assert 2<=n<=62
    seq=''.join(format(ord(ch)-63,'06b') for ch in code[1:])
    assert len(seq)>=n*(n-1)//2 and '1' not in seq[n*(n-1)//2:]
    return n,[(i,j) for b,(i,j) in zip(seq,((i,j) for j in range(n) for i in range(j))) if int(b)^int(flip)]
def adj(n,E):
    A=[[0]*n for _ in range(n)]
    for i,j in E:A[i][j]=A[j][i]=1
    return A
def charpoly(n,E):
    A=adj(n,E)
    cur=[[int(i==j) for i in range(n)] for j in range(n)]
    # Faddeev-LeVerrier, C(x)=det(xI-A)
    answer=[1]
    for k in range(1,n+1):
        cur=[[sum(x*y for x,y in zip(row,col)) for col in A] for row in cur]
        v,r=divmod(-sum(cur[i][i] for i in range(n)),k)
        assert r==0
        answer.append(v)
        for i in range(n):cur[i][i]+=v
    assert not any(any(row) for row in cur)
    return answer
def dia(n,E):
    D=[[0 if i==j else 1 if (min(i,j),max(i,j)) in E else n+1 for i in range(n)] for j in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    x=max(map(max,D))
    return x if x<n else None
def induced(n,E):
    e=[(1<<i)|(1<<j) for i,j in E]
    return [sum(t&S==t for t in e) for S in range(1<<n)]
def family(n,E):
    f=induced(n,E)
    hist=[Counter() for _ in range(n+1)]
    for S,y in enumerate(f):hist[S.bit_count()][y]+=1
    g=[max(v) for v in hist]
    U=[[] for _ in range(n+1)]
    for S,y in enumerate(f):
        if y==g[S.bit_count()]:U[S.bit_count()].append(S)
    return f,hist,g,U
def best_chains(U):
    """Any strictly increasing ranks. Count all chains and provide a witness."""
    dp={0:(1,[])}
    for layer in U:
        nxt={}
        for s in layer:
            c=0; path=None
            for t,(w,p) in dp.items():
                if t&s==t and w:
                    c+=w;path=p+[s]
            if c:nxt[s]=(c,path)
        if not nxt:return 0,[]
        dp=nxt
    return sum(w for w,p in dp.values()),next(iter(dp.values()))[1]
def obstruction(U):
    n=len(U)-1
    if best_chains(U)[0]:return []
    for k in range(2,n):
        for ranks in combinations(range(1,n),k):
            if not best_chains([U[i] for i in ranks])[0]:return list(ranks)
    raise AssertionError
def witness(code,flip=0):
    n,E=decode(code,flip)
    A=adj(n,E);deg=set(map(sum,A));assert len(deg)==1
    d=deg.pop()
    f,h,g,U=family(n,E)
    p,path=best_chains(U)
    chain=[(y^x).bit_length()-1 for x,y in zip(path,path[1:])]
    return dict(g6=code,flip=int(flip),n=n,d=d,E=E,diam=dia(n,E),
                co_diam=dia(n,decode(code,1-int(flip))[1]),charpoly=charpoly(n,E),
                distribution=[sorted(v.items()) for v in h],profile=g,
                optimal=[len(layer) for layer in U],chains=p,order=chain,bad=obstruction(U),
                adjacent=[best_chains(U[i:i+2])[0] for i in range(n)],
                adjacent3=[best_chains(U[i:i+3])[0] for i in range(n-1)])
def all_mixed(x,y,mode='both'):
    """Check a submitted pair from an independent computation."""
    a,b=[witness(*g) for g in (x,y)]
    for t in ('n','d','profile'):assert a[t]==b[t]
    assert a['chains']==0<b['chains']
    if mode in ('both','ising'):assert a['distribution']==b['distribution']
    if mode in ('both','spectrum'):assert a['charpoly']==b['charpoly']
    return dict(no=a,yes=b)
