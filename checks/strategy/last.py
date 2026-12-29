"""Sharper edge at depth 519. Only the regular groups are charged.
This script drops group zero and gives away all its successes.
It reuses the split generator from certify.py. The independent program
bounds.cpp instead fills tables iteratively from depth zero.
"""
from functools import cache
import sys
from certify import choices,reveal,first
from leaves import G

@cache
def one(d,g):
    """Regular groups only. One fixed pad shared by every group.
    Cap at 511 successes on a single group, even if a gate exception
    has been sent into the other child from that very group.
    """
    if not g:return 0
    if not d:return 1
    bit=max(one(d-1,x)+one(d-1,g-x) for x in range(g+1))
    point=1+one(d-1,g)
    complement=min(511,1+one(d-1,1))+one(d-1,g-1)
    return min(511*g,1<<d,max(bit,point,complement))

@cache
def F(d,S):
    a,b,w=S
    assert w<0 and b<=1
    if b==0:return one(d,a)
    if a==0:return min(510,one(d,b))
    if not d:return 1
    return min(1<<d,max(F(d-1,X)+F(d-1,Y)+e for X,Y,e,_ in choices(S)))

@cache
def H(d,l,S,r):
    a,b,w=S
    if not l or not a+b:return 0
    if not d:return int(not r)
    if l==1 and not r:return F(d,S)
    n=1<<l
    tail=(n//2)*F(d-l,S) if d>=l else 1<<(d-1)
    tag=H(d-1,l-1,S,r)+tail
    if l>=2 and (not r or min(a,b)==0):return tag
    z=sum(H(d-1,l,T,False) for T in reveal(S))
    gate=max(H(d-1,l,X,r)+H(d-1,l,Y,r)+e*(n-1) for X,Y,e,_ in choices(S))
    return min(1<<d,max(tag,z,gate))

@cache
def U(k,l,puncture):
    g=(1<<k)-puncture
    if not g or l==0:return 0
    d=509+k+l
    if l==1:
        # Every certified regular path has a pad observation
        # or the last tag query. Replace the latter by the pad,
        # move that observation to the front and skip the old query.
        return 2*one(d-1,g)
    tag=U(k,l-1,puncture)+(1<<l)*G(509+k,g)
    bit=U(k-1,l,puncture)+U(k-1,l,0) if k else 0
    pad=2*H(d-1,l,(g,0,-1),False)
    gate=max(2*(H(d-1,l,S,True)+((1<<l)-1)*e) for S,e,_ in first(g,0))
    return max(tag,bit,pad,gate)

def verify():
    sys.setrecursionlimit(8000)
    print('Depth 519. k, homogeneous capacity, regular losses for 1-4 residual tag bits')
    for k in range(1,7):
        g=(1<<k)-1
        print(k,one(509+k,g),*[g*1022*((1<<l)-1)-U(k,l,1) for l in range(1,5)])
    errors=63*1022*15-U(6,4,1)
    print('Unavoidable errors',errors,'upper on score',2**20-errors)
    assert errors==1798

if __name__=='__main__':
    assert __debug__
    verify()
