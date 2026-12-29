"""Exact upper certificate for the 20-question experiment.

The input to each recurrence is only a list of group counts. A state is
(a,b,w): a regular groups with ordinary pad 0, b with ordinary pad 1.
w=-1 means group 0 absent, w=0 or 1 gives its ordinary pad. Group 0
occurs on all tags. Every regular group omits the all-zero tag while
that tag is still possible. R=True requires paying for the missing
easy twin via a set tag bit or a pad observation.

See Score.pdf for the proof of the relaxations. No search over strategies
or use of their lower bounds in these recurrences.
"""
from functools import cache
from itertools import product
from fractions import Fraction

none=-1
def size(S):
    a,b,w=S
    return a+b+int(w!=none)
def empty(S):return size(S)==0

@cache
def choices(S):
    """Ordinary splits and negative gates.
    Each record describes both children and the maximum number
    of extra labels per regular tag and per group-zero tag.
    """
    a,b,w=S
    assert a>=0 and b>=0 and w in (-1,0,1)
    result=[]
    # Give the player every group cut. We can put group zero
    # in the first child by interchanging the children.
    for i,j in product(range(a+1),range(b+1)):
        result.append(((i,j,w),(a-i,b-j,none),0,0))
    # A negative gate can touch one regular group and group
    # zero. A selected group flips its usual answer iff c=1.
    for selected,c in product((-1,0,1),(0,1)):
        if selected>=0 and not S[selected]:continue
        A=[a,0,none];B=[0,b,none]
        if selected>=0 and c:
            if selected==0:A[0]-=1;B[0]+=1
            else:B[1]-=1;A[1]+=1
        if w!=none:(A,B)[w^c][2]=w
        result.append((tuple(A),tuple(B),int(selected>=0),int(w!=none)))
    return tuple(result)

def reveal(S):
    a,b,w=S
    return (a,0,0 if w==0 else none),(0,b,1 if w==1 else none)

@cache
def F(d,S):
    """Known ordinary pad per group. No tag. Give a free
    successful leaf to each possible exception of this test.
    """
    if empty(S):return 0
    if d==0:return 1
    return min(1<<d,max(F(d-1,L)+F(d-1,R)+e+h for L,R,e,h in choices(S)))

def full(d,l,S):
    # Independent full l-bit tag, known ordinary pad.
    if d<l:return int(not empty(S))<<d
    return (1<<l)*F(d-l,S)

@cache
def H(d,l,S,required):
    a,b,w=S
    if empty(S):return 0
    if not l or a+b==0:return full(d,l,(0,0,w))
    if not d:return int(w>=0 or not required)
    # A tag can be moved first under either condition. With two
    # ordinary pad values and a pending obligation we do NOT
    # assume this. That version of the exchange lemma is false.
    T=H(d-1,l-1,S,required)+full(d-1,l-1,S)
    if l>=2 and (not required or min(a,b)==0):return T
    U=sum(H(d-1,l,L,False) for L in reveal(S))
    t=1<<l
    V=max(H(d-1,l,L,required)+H(d-1,l,K,required)+(t-1)*e+t*h
          for L,K,e,h in choices(S))
    return min(1<<d,max(T,U,V))

def first(g,w):
    # First negative gate. Each branch has groupwise fixed
    # pads after charging all possible exceptions to that branch.
    n=g-w
    for e,c in product(range(1+int(n>0)),range(2)):
        yield (n-e*c,e*c,c if w else none),e,w

@cache
def B(k,w,m=9):
    """Full hard problem on one tag with k free group bits.
    At depth m+1+k. Both pads still present.
    """
    g=1<<k;d=k+1+m
    a=max(2*(F(d-1,S)+e+h) for S,e,h in first(g,w))
    if k:a=max(a,B(k-1,w,m)+B(k-1,0,m))
    return a

@cache
def U(k,l,w,m=9):
    """Unqueried pads, l undecided tag bits including possible zero."""
    d=k+l+1+m
    g=1<<k;t=1<<l
    if not l:return 2*(d+1)*w
    if g==w:return t*B(0,1,m)
    T=U(k,l-1,w,m)+t//2*B(k,w,m)
    I=U(k-1,l,w,m)+U(k-1,l,0,m) if k else 0
    Z=2*H(d-1,l,(g-w,0,0 if w else none),False)
    P=max(2*(H(d-1,l,S,True)+(t-1)*e+t*h) for S,e,h in first(g,w))
    return max(T,I,Z,P)

def report(v=6,m=9):
    print('k, regular B, corner B, U(k,l,0), U(k,l,1) for l=0 through',v-2)
    for k in range(v+1):
        print(k,B(k,0,m),B(k,1,m),*[tuple(U(k,l,w,m) for l in range(v-1)) for w in range(2)])
    marker=2**(2*v-1)
    easy=2*((1<<v)-1)*((1<<m)-1)
    certified=U(v,v-2,1,m)
    total=1<<(2*v+m-1)
    print('Full hard per tag',B(v,1,m))
    print('Without interleaving, including zero', (2**(v-2)-1)*B(v,1,m)+marker+easy+2*(m+4))
    print('Marker',marker,'easy principal',easy,'certified hard',certified)
    print('Memoized records',*[fn.cache_info().currsize for fn in (F,H,B,U)])
    result=marker+easy+certified
    print('Upper',result,'/',total,Fraction(result,total),result/total)
    return result

if __name__=='__main__':
    assert __debug__
    assert report()==87732
