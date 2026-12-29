"""Exact face counts and short transverse-field closed walks for the certificate."""
from graphs import *
from itertools import permutations
from pathlib import Path
import json
root=Path(__file__).resolve().parents[1]
def base():
    import sys
    sys.path.insert(0, str(root.parent))
    from demo import GOOD, BAD
    def data(lists):
        return dict(n=len(lists),E=[(i,j) for j,A in enumerate(lists) for i in A])
    return dict(yes=data(GOOD), no=data(BAD))
def faces(obj,r):
    """Counts with the r directions unordered up to orientation-preserving coordinate permutation."""
    n,E=obj['n'],obj['E']
    f=induced(n,E);h=Counter()
    idx=[tuple(sum(1<<p[i] for i in range(r) if t>>i&1) for t in range(1<<r))
         for p in permutations(range(r))]
    for T in combinations(range(n),r):
        a=[sum(1<<T[i] for i in range(r) if v>>i&1) for v in range(1<<r)]
        mask=a[-1]
        X=((1<<n)-1)^mask;S=X
        while True:
            b=[f[z|S] for z in a]
            c=min(tuple(b[i] for i in p) for p in idx)
            h[S.bit_count(),c]+=1
            if not S:break
            S=(S-1)&X
    return h
def delta(a,b):
    h=a.copy();h.subtract(b)
    return Counter({k:v for k,v in h.items() if v})
def walks3():
    C=Counter()
    for z in range(8):
        for p in set(permutations((1,1,2,2,4,4))):
            s=z;L=[]
            for m in p:L.append(s);s^=m
            assert s==z
            C[tuple(sorted(L))]+=1
    assert sum(C.values())==720
    return C
def walk_hist(D,rule):
    H=Counter(); W=walks3()
    for (k,b),mult in D.items():
        a=[rule(k+i.bit_count(),t) for i,t in enumerate(b)]
        for pattern,freq in W.items():
            H[tuple(sorted(a[z] for z in pattern))]+=mult*freq
    return Counter({k:v for k,v in H.items() if v})
def trace(H,M):
    # [z^6] tr((D+zA)^l) via formal log determinant
    sums=[0]*(M+1)
    for a,c in H.items():
        p=[1]+[0]*(M-6)
        for v in a:
            for i in range(1,len(p)):p[i]+=v*p[i-1]
        for j,x in enumerate(p):sums[6+j]+=x*c
    assert all(i*x%6==0 for i,x in enumerate(sums))
    return {i:i*x//6 for i,x in enumerate(sums) if x}
def main():
    P=base();y,n=P['yes'],P['no']
    for r in range(4):
        a,b=faces(y,r),faces(n,r);D=delta(a,b)
        print(json.dumps(dict(face=r,count=sum(a.values()),keys=[len(a),len(b)],
              extra=sum((a-b).values()),signed_classes=len(D))),flush=True)
        if r<=2:assert a==b
        if r==3:assert D
    for name,rule in [('induced',lambda k,e:e),('zero_field',lambda k,e:22-8*k+4*e),
            ('unit_field',lambda k,e:22-8*k+4*e+11-2*k),
            ('integer_pair',lambda k,e:(k,e))]:
        H=walk_hist(D,rule)
        data=trace(H,24) if name!='integer_pair' else None
        print(json.dumps(dict(diagonal=name,signed_classes=len(H),extra=sum((+H).values()),traces=data)),flush=True)
if __name__=='__main__':main()
