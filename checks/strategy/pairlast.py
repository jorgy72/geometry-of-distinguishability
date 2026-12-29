"""An interleaved strategy on the last two tag possibilities.

The key uses an available positive co-singleton in a common minus
channel. It serves as a pad query on every difficult principal row.
"""
from itertools import product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Fr
from million import n,h,Q,w,symp,mark_assignment,FULL
from trades import sparse_dense,marked
from corner import corners,zero_corner
@lru_cache(None)
def routing(i,j):return bool(symp(i,j))
@lru_cache(None)
def dense(i,j=0):
    return next(c for c in range(1,h+1) if routing(i,c) and not routing(j,c))
@lru_cache(None)
def shared(i,j):
    return next(c for c in range(1,h+1) if routing(i,c) and routing(j,c))
M=mark_assignment(32)
@lru_cache(None)
def bank(i,j):
    used={M.get(k*w+t,-1)%16 for k in (i,j) for t in (0,1)}
    return next(a for a in range(16) if a not in used)
@lru_cache(None)
def check_codes():
    mu,_=sparse_dense(n,2)
    idx={g.marker for g in marked({FULL^1:mu[FULL^1],FULL:mu[FULL]},2,True)[2] if g.S==FULL^1 and g.sign==1}
    assert len(idx)==127
    assert all(((1<<33)-1)^((1<<a)|(1<<(16+a))) in idx for a in range(16))
    return True

def answer(row,q):
    i,t,x,z=row
    key,j,k,c=q
    if key=='z':return z
    if key=='t':return t>>j&1
    if key=='i':return i>>j&1
    if x==n:
        return z^(int(key!='co' or M.get(i*w+t) not in (k,k+16)))
    if key=='thin':return z^((i==0 or i==j) and (c^(x==k)))
    on=not t and routing(i,j)
    if key=='co':return z^(on and x!=0)
    if key=='whole':return z^on
    assert key=='dense'
    return z^(on and x>>k&1)
def cut(rows,q):
    R,S=[],[]
    for row in rows:(R,S)[answer(row,q)].append(row)
    return R,S
def dense9(rows,j):
    sig={tuple(answer(s,('dense',j,k,0)) for k in range(9)) for s in rows}
    assert len(sig)==len(rows)
    return len(rows)

def small(rows,remaining):
    if len(rows)<2:return len(rows)
    assert remaining>0
    i,t,x,z=rows[0]
    a,b,c,d=rows[1]
    if i!=a:q=('i',(i^a).bit_length()-1,0,0)
    elif t!=b:q=('t',(t^b).bit_length()-1,0,0)
    elif z!=d:q=('z',0,0,0)
    else:q=('thin',i or 1,x if x!=n else c,int(max(x,c)==n))
    U,V=cut(rows,q)
    assert U and V
    return small(U,remaining-1)+small(V,remaining-1)

def fold(A,B,trace=False):
    assert A and B and A!=B
    assert check_codes()
    rows=list(product((A,B),(0,1),range(n+1),range(2)))
    # 12 steps. First the marked positive co-singleton of label zero.
    first=('co',shared(A,B),bank(A,B),0)
    score=0
    for z,rz in enumerate(cut(rows,first)):
        for b,rb in enumerate(cut(rz,('thin',A,1,1))):
            a=b^z
            major,other=(A,B) if a else (B,A)
            # Ten more steps. Peel a fresh hard label on every step.
            # The first side branch contains almost all the other easy group.
            bulk,branch=cut(rb,('thin',major,2,0))
            if z:bulk,branch=branch,bulk
            known=dense9(branch,dense(other,major))
            peeled=[]
            extra=[(0,0)] if a else [(3,1),(0,0)]
            for k,(x,c) in enumerate(extra+[(j,0) for j in range(4,13-len(extra))]):
                R,S=cut(bulk,('thin',major,x,c))
                if z^c:R,S=S,R
                assert S and (len(S)==1 or 8-k>=len(S)-1)
                known+=small(S,8-k)
                peeled.append(len(S))
                bulk=R
            assert len(peeled)==9 and bulk
            score+=known+1
            if trace:print('pair',A,B,'first two',z,b,'dense group',other,'dense leaves',len(branch),
                       'small',peeled,'bulk',len(bulk),'identified',known+1)
    assert score==2*1024+2*24+2
    return score

def verify():
    # Ask t3,t2,t1 first. If any is one, resolve t0 and use the hard
    # strategy of corner.py. Otherwise the tag is zero or one.
    h4=corners()
    z4=zero_corner()
    score=14*(60*24+h4)
    # In the last two tags resolve high address bits.
    # 00**** with all but the last two i bits zero is handled by reading t0
    # leading to the two different corner strategies with 12 steps left.
    score+=h4+z4
    for A in range(4,64,2):
        score+=fold(A,A+1,trace=A==4)
    assert score==87730
    print('Interleaved full score',score,Fr(score,2**20),score/2**20)
if __name__=='__main__':
    assert __debug__
    verify()
