"""Leaf bounds on the hard part of the million-row example.
Checks discrete inequalities and compares to exact small optimal trees.
"""
from itertools import product
from functools import cache
from fractions import Fraction as Fr

def G(b,g):
    if not g:return 0
    return 1+sum(min(g,1<<j) for j in range(b))

def upper(B=20,q=63):
    F=[int(i>0) for i in range(q+1)]
    V=F.copy()
    for b in range(1,B+1):
        A=[0];C=[0]
        for g in range(1,q+1):
            # Relax all single-label singleton branches and group splits.
            A.append(min(1<<b,max([1+F[g]]+[1+F[x]+F[g-x] for x in range(1,g)])))
            C.append(min(1<<b,max([2*(1+F[g])]+[V[x]+V[g-x] for x in range(1,g)])))
            assert A[-1]<=G(b,g)+g-1 and C[-1]<=2*G(b,g)
            assert all(G(b-1,x)+G(b-1,g-x)<=G(b,g) for x in range(g+1))
        F,V=A,C
    return V

def tag_bound(b,k,g,missing):
    # Pull the k bits in front, stopping a level early on one word when
    # the tag cube is missing its zero. Valid when b>=k.
    return 2*(((1<<k)-2)*G(b-k,g)+G(b-k+1,g) if missing else (1<<k)*G(b-k,g))

def exact(n,g,k,b,missing,flipped):
    T=tuple(range(int(missing),1<<k))
    assert T
    W=list(product(range(n),range(g),T,(0,1) if flipped else (0,)))
    full=(1<<len(W))-1
    probes=set()
    # Strengthen the experiment by allowing arbitrary group bit cuts.
    def post(f):
        v=sum(int(f(i,c,t,z))<<u for u,(i,c,t,z) in enumerate(W))
        if v and full^v:probes.add(min(v,full^v))
    for j in range(k):post(lambda i,c,t,z:t>>j&1)
    for v in range(1,1<<g):post(lambda i,c,t,z:v>>c&1)
    for a,j,s in product(range(g),range(n+1),(0,1)):
        post(lambda i,c,t,z:z^((a==c)&(s^(i==j))))
    post(lambda i,c,t,z:z)
    @cache
    def best(S,d):
        if S.bit_count()<2 or d==0:return int(bool(S))
        if S.bit_count()<=d+1:return S.bit_count()
        limit=min(S.bit_count(),1<<d);score=1
        cuts=sorted({min(S&x,S&~x) for x in probes}-{0},key=lambda x:abs(S.bit_count()-2*x.bit_count()))
        for X in cuts:
            score=max(score,best(X,d-1)+best(S^X,d-1))
            if score==limit:break
        return score
    return best(full,b)

def verify():
    V=upper()
    for n,g,k,b,missing in [(5,1,0,4,0),(5,2,0,4,0),(4,3,0,5,0),
                            (4,2,1,5,0),(3,2,2,5,1),(3,3,2,6,1),(7,2,2,5,1)]:
        value=exact(n,g,k,b,missing,True)
        target=tag_bound(b,k,g,missing)
        assert value<=target
        split=(2**k-2*missing)*exact(n,g,0,b-k,False,True)
        if missing:split+=exact(n,g,0,b-k+1,False,True)
        assert value==split
        base=exact(n,g,0,b,0,False)
        assert base<=G(b,g)+g-1
        print('n g k b missing',n,g,k,b,missing,'optimal',value,
              'with forced tag prefix',split,'bound',target)
    hard=tag_bound(20,4,63,True)
    special=tag_bound(20,4,1,False)
    direct=1024*2+63*511*2
    U=direct+hard+special
    L=1024*63+961*24
    assert (hard,special,direct,L,U)==(20946,544,66434,87576,87924)
    print('singleton upper',hard,'all-plus upper',special,'rest',direct)
    print('uniform at 20',L,U,Fr(L,2**20),Fr(U,2**20),L/2**20,U/2**20)
if __name__=='__main__':
    assert __debug__
    verify()
