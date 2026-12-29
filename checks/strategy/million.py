"""Build and check the 2^20-state pair, using exact factors instead of 9.68 TB.
No fitted parameters. Pure Python. The --full option additionally computes the
positive and negative Gram matrices over the 586,115 gate occurrences per channel
by directly packed bit strings. --export writes a transient binary base for the
independent C++ reader; see the reproduction guide.
"""
from itertools import product,combinations
from collections import Counter
from math import comb
from fractions import Fraction
from hashlib import sha256
import sys
from trades import allbits, marked, sparse_dense, labels, parity
from catalog import transpose

m=9;v=6
n=(1<<m)-1
h=(1<<v)-1
w=1<<(v-2)
f=2*v-2
Q=1<<f
N=2*Q*(n+1)
FULL=allbits(n)

def symp(i,j):
    odd=0b101010
    return parity(((((i&odd)>>1)|((i&(odd>>1))<<1)) & j))

def make_list():
    def rule(i,t):
        if i==0:return allbits(h),0
        return (1<<(i-1),0 if t else sum(symp(i,k)<<(k-1) for k in range(1,h+1)))
    return [rule(*divmod(y,w)) for y in range(Q)]

def check_list(seq):
    assert len(seq)==Q
    assert all(p and not p&z for p,z in seq)
    assert Counter((p.bit_count(),z.bit_count()) for p,z in seq)=={
        (1,0):h*(w-1),(h,0):w,(1,2*w):h}
    c,d=[transpose([p[j] for p in seq],h) for j in range(2)]
    assert len(set(c+d))==2*h
    for i in range(h):
        assert c[i].bit_count()==d[i].bit_count()==2*w
        for j in range(i):
            assert (c[i]&c[j]).bit_count()==(d[i]&d[j]).bit_count()==w
            assert (c[i]&d[j]).bit_count()==(d[i]&c[j]).bit_count()==symp(i+1,j+1)
    # A single gate paired with an unpadded address bit is balanced by
    # the two copies of each pad. The raw list is NOT conditionally symmetric.
    address=transpose(range(Q),f)
    assert len(set(address))==f and all(x.bit_count()==Q//2 for x in address)
    bad=sum((x&a).bit_count()!=(y&a).bit_count()
            for x,y in zip(c,d) for a in address)
    assert bad>0
    print('Joint-law steering check',h,'channels',Q,'addresses. Raw address correlations',bad)

def mark_assignment(banks):
    # Marker on every address. Bank bits on non-unit addresses, ordinary
    # markers on 0, all unit addresses and all other unused addresses.
    # -1 designates the ordinary all-one marker.
    special=[y for y in range(Q) if y.bit_count()>1][:banks]
    assert len(special)==banks
    return {y:j for j,y in enumerate(special)}

def local_gates():
    mu,(basis,sz,coef)=sparse_dense(n,2)
    assert sz==1024 and coef==[-64896,128]
    assert mu[FULL]==64897
    bits,R,gs=marked(mu,2,True)
    assert (bits,R)==(16,33)
    catalogue=list(gs)
    assert len(catalogue)==len(set(catalogue))==586115
    assert all(g.S and g.marker>>32==1 for g in catalogue)
    assert all(min(g.S.bit_count(),n-g.S.bit_count())<=1 for g in catalogue if g.sign==-1)
    # Recover each signed marginal after marking. A nonempty coefficient
    # may involve many distinct signed copies, in both orientations.
    net=Counter();toggles=[Counter() for _ in range(R)]
    digest=sha256()
    for g in catalogue:
        net[g.S]+=g.sign
        a=allbits(R)^g.marker
        while a:
            bit=(a&-a).bit_length()-1
            toggles[bit][g.S]+=g.sign
            a&=a-1
        digest.update(g.S.to_bytes(64,'little')+bytes([g.sign==1])+g.marker.to_bytes(5,'little'))
    assert net==mu
    assert all(not any(c.values()) for c in toggles)
    # All nonempty support moments through order 2 for every named label pair.
    W=list(mu)
    pos=[mu[g] for g in W if mu[g]>0]
    neg=[-mu[g] for g in W if mu[g]<0]
    for weights in pos,neg:assert len(set(weights))<=2
    # Group by multiplicity so the dot products reduce to a few bit counts.
    members=transpose(W,n)
    cls={k:sum(1<<j for j,g in enumerate(W) if mu[g]==k) for k in set(mu.values())}
    for i in range(n):
        for j in range(i+1):
            u=members[i]&members[j]
            assert sum(k*(u&C).bit_count() for k,C in cls.items())==0
    print('Signed support and marker identities verified, base sha256',digest.hexdigest())
    return catalogue

def packed_gate_check(gs):
    # No reduction by support or by marker symmetry in this second check.
    import numpy as np
    L=len(gs)
    a=np.frombuffer(b''.join(g.S.to_bytes(64,'little') for g in gs),dtype='u1').reshape(L,64)
    b=np.frombuffer(b''.join(g.marker.to_bytes(5,'little') for g in gs),dtype='u1').reshape(L,5)
    pos=int.from_bytes(np.packbits(np.fromiter((g.sign==1 for g in gs),'u1'),bitorder='little'),'little')
    neg=allbits(L)^pos
    def split(M,lim):
        X=np.packbits(np.unpackbits(M,axis=1,bitorder='little').T,axis=1,bitorder='little')
        return [int.from_bytes(t,'little') for t in X[:lim]]
    A=split(a,n)
    Z=split(b,33)
    assert Z[-1]==allbits(L)
    plus=[t&pos for t in A]
    minus=[t&neg for t in A]
    for i,p in enumerate(plus):
        for j in range(i+1):
            assert (p&plus[j]).bit_count()==(minus[i]&minus[j]).bit_count()
        for z in Z:assert (p&z).bit_count()==(minus[i]&z).bit_count()
    print('Direct packed gate check',n*(n+1)//2,'same-sign label pairs and',33*n,'marker pairs')

def base_decode(gs):
    # All-one marker signatures guarantee the same selected answer on
    # the one reserved label at each address.
    base={(g.S,g.sign):idx for idx,g in enumerate(gs) if g.marker==allbits(33)}
    coord=labels(n,m)
    def bits(sets,sign):
        V=[base[S,sign] for S in sets]
        assert len(set(V))==len(V)
        return V,transpose([gs[j].S | (1<<n) for j in V],n+1)
    da,D=bits(coord,1)
    assert D==list(range(n+1))
    f1,A=bits([FULL^x for x in coord],1)
    f2,B=bits([coord[0]^coord[1]]+[FULL^x for x in coord[1:]],1)
    assert A==[n^i for i in range(n)]+[n]
    assert B==[t^((t>>1)&1) for t in A[:-1]]+[n]
    hb,H=bits([(1<<i)^(FULL if i&1 else 0) for i in range(n-1)],-1)
    def decoder(L):
        result={}
        for pad,i in product(range(2),range(n+1)):
            key=(H[i]^(-pad))&allbits(L)
            result.setdefault(key,(pad,i))
        return result
    cert=decoder(n-1)
    short=decoder(10)
    assert len(cert)==2*(n+1) and len(short)==2*12
    return D,A,B,H,cert,short,(da,f1,f2,hb)

def verify_decoders(seq,gs):
    D,A,B,H,cert,short,panels=base_decode(gs)
    DA,FA,FB=1+f+m,f+h*m,f+h*(n-1)
    DB=f+n-1
    assert (DA,FA,DB,FB)==(20,577,520,32140)
    # The fixed B decoder reads all h local panels but can ignore
    # all except the first plus block. Chosen adaptive queries depend
    # only on the unpadded address bits; their answers are the same.
    count=0
    recovered=0
    digest=sha256()
    for y,(plus,minus) in enumerate(seq):
        c=(plus&-plus).bit_length()-1
        assert (plus>>c)&1
        both=plus==allbits(h)
        # Compare all selected A fixed transcripts within this address.
        # Distinct addresses have different common answers.
        repeat=sum(((plus>>j)&1)<<(m*j) for j in range(h))
        alltest=allbits(h*m)
        fixed=set()
        for pad,i in product(range(2),range(n+1)):
            dense=D[i]^(pad*n)
            assert dense^(pad*n)==i
            if i!=n:
                j=repeat*A[i]
                if plus&2:j^=(A[i]^B[i])<<m
            else:j=alltest
            sig=j^(pad*alltest)
            assert sig not in fixed
            fixed.add(sig)
            key=H[i]^(allbits(n-1)*pad)
            assert cert[key]==(pad,i)
            if minus:
                # At a minus channel in B, positive address gates reveal i.
                active=(minus&-minus).bit_length()-1
                assert (seq[y][1]>>active)&1 and dense^(pad*n)==i
                right=True
            else:
                # Same B channel as the unrestricted B decoder, truncated.
                right=short[key&allbits(10)]==(pad,i)
            count+=int(right)
            recovered+=1
            digest.update(sig.to_bytes((h*m+7)//8,'little')+key.to_bytes((n-1+7)//8,'little'))
        assert len(fixed)==2*(n+1)
    assert recovered==N==1048576
    assert count==87576
    print('All states decoded',recovered,'depth A/B',DA,DB,'fixed A/B',FA,FB)
    print('Restricted B strategy correct',count,'out of',N,'digest',digest.hexdigest())
    return count

def G(b,R):
    return 0 if not R else 1+sum(min(R,1<<j) for j in range(b))
def bounds():
    R=h*(w-1)
    # Exhaust the concavity and recurrence inequalities used by the bound.
    for b in range(1,21):
        V=[G(b-1,i) for i in range(R+1)]
        assert all(2*V[i]>=V[i-1]+V[i+1] for i in range(1,R))
        for i in range(1,R+1):
            assert G(b,i)>=V[i//2]+V[i-i//2]
            assert G(b,i)==V[i]+min(i,1<<(b-1))
    U=N-2*n*(R+w)+2*(R+G(20,R)+G(20,w))
    assert U==89816
    print('Upper B at 20',U,'unrestricted easy allowance',N-2*n*(R+w))
    return U

def main():
    seq=make_list()
    check_list(seq)
    catalogue=local_gates()
    if '--full' in sys.argv:packed_gate_check(catalogue)
    assign=mark_assignment(32)
    assert all(y.bit_count()>1 for y in assign)
    P=h*len(catalogue)+1+f
    assert P==36925256
    print('Dimensions',N,P,'Gram pairs',N*(N+1)//2,P*(P+1)//2)
    L=verify_decoders(seq,catalogue);U=bounds()
    print('Success bounds',Fraction(L,N),Fraction(U,N),L/N,U/N)
    if '--export' in sys.argv:
        with open(sys.argv[sys.argv.index('--export')+1],'wb') as out:
            for g in catalogue:
                out.write(g.S.to_bytes(64,'little')+bytes([g.sign==1])+g.marker.to_bytes(5,'little'))
if __name__=='__main__':
    assert __debug__
    main()
