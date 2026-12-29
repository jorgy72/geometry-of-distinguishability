"""Solver-free replay of the histogram and optimal-gap certificates.
Use with assertions enabled. Optional --raw consumes panel_laws output on stdin.
Optional --dump emits matrices (one file per size and level) in a scratch directory.
"""
from pathlib import Path
import numpy as np
from math import comb, factorial
from itertools import permutations, combinations
from collections import Counter, defaultdict
import argparse, json, sys
from fractions import Fraction
E=Path(__file__).resolve().parents[1]/'evidence'
def read(name):return json.loads((E/(name+'.json')).read_text())
def orbits(k,reps):
    # Check the canonical mask of each full orbit and count all labeled graphs.
    edges=[(i,j) for j in range(k) for i in range(j)]
    act=list(permutations(range(k)))
    ref={tuple(sorted(t)):1<<i for i,t in enumerate(edges)}
    step=np.array([[ref[tuple(sorted((p[i],p[j])))] for p in act]
                   for i,j in edges],dtype=np.int32)
    n=0
    assert reps==sorted(set(reps))
    for v in reps:
        assert 0<=v<1<<len(edges)
        a=np.zeros(len(act),np.int32)
        for i in range(len(edges)):
            if v>>i&1:a+=step[i]
        assert a.min()==v
        mult=int((a==v).sum())
        assert factorial(k)%mult==0
        n+=factorial(k)//mult
    assert n==1<<len(edges)
def independent(k,r):
    # Calculate every induced count; mixed scores follow by inclusion-exclusion.
    n=len(r)
    g=np.array(r,np.int64)
    t=np.arange(1<<k,dtype=np.int32)
    h=np.zeros((1<<k,n),np.int32)
    for j in range(k):
        for i in range(j):
            h[(t>>j&t>>i&1)==1]+=(g>>(j*(j-1)//2+i)&1).astype(np.int32)
    bc=np.array([s.bit_count() for s in range(1<<k)])
    ok=np.zeros_like(h,dtype=np.int64)
    ok[0]=1
    gh=[np.zeros(n,np.int32)]; ways=[np.ones(n,np.int32)]
    for l in range(1,k+1):
        w=np.flatnonzero(bc==l)
        best=h[w].max(axis=0)
        gh.append(best)
        ways.append((h[w]==best).sum(axis=0))
        for s in w:
            ok[s]=(best==h[s])*sum(ok[s-2**j] for j in range(k) if s>>j&1)
    # Enumerate roles as common part, first-only part, second-only part, neither.
    def sets(t,l):
        for x in combinations([i for i in range(k) if t>>i&1],l):
            yield sum(1<<i for i in x)
    univ=(1<<k)-1
    allh={}
    idx=np.arange(n)
    for x in range(k+1):
        for y in range(x,k-x+1):
            for c in range(k-x-y+1):
                d=(x+c)*(y+c)-c
                block=np.zeros((d+1,n),np.int64)
                for both in sets(univ,c):
                    for only1 in sets(univ^both,x):
                        base=h[both]-h[only1]
                        for only2 in sets(univ^both^only1,y):
                            val=base+h[both|only1|only2]-h[only2]
                            block[val,idx]+=1
                assert np.all(block.sum(axis=0)==comb(k,c)*comb(k-c,x)*comb(k-c-x,y))
                allh[x,y,c]=block
    degrees=h[-1]-h[[univ-2**j for j in range(k)]]
    degrees.sort(axis=0)
    attrs=[(tuple(a),tuple(b),tuple(c)) for a,b,c in zip(np.array(gh).T,degrees.T,np.array(ways).T)]
    return ok[-1].tolist(),allh,attrs
def matrix(blocks,l):
    rows=[row for (x,y,_),B in sorted(blocks.items()) if l==2 or (l==1 and x==0) or x+y==0
          for row in B if row.any()]
    return np.stack(rows)
def ranklower(A,p=65521):
    # Over a prime field. A nonzero minor remains nonzero over the rationals.
    # Select a pivot column per new row and update the remaining rows.
    X=A.copy()%p
    r=0
    for i,v in enumerate(X):
        if not np.any(v):continue
        j=np.flatnonzero(v)[0]
        a=(X[i+1:,j]*pow(int(v[j]),-1,p))%p
        y=np.flatnonzero(a)
        if len(y):
            X[i+1+y]=(X[i+1+y]-a[y,None]*v)%p
        r+=1
        if r==X.shape[1]:return r
    return r
def relation(R,A,z,m):
    assert len(set(r for r,_ in z))==len(z) and all(t!=0 for _,t in z)
    if not z:return {}
    assert sum(t for _,t in z)==0 and sum(abs(t) for _,t in z)==2*m
    w={R.index(v):t for v,t in z}
    q=sum((A[:,i].astype(object)*t for i,t in w.items()))
    assert not q.any()
    return w
def optimal(R,A,c,a):
    gap=Fraction(a['gap'])
    w=relation(R,A,a['witness'],a['size'])
    assert gap>=0 and sum(c[i]*t for i,t in w.items())==gap*a['size']
    assert gap>0 or not w
    t=a['denominator']
    assert t>0
    v=t*np.array(c,dtype=object)
    for i,q in a['contrast']:
        assert 0<=i<len(A)
        v+=q*A[i].astype(object)
    assert a['bounds']==[min(v),max(v)]
    assert Fraction(max(v)-min(v),t)==gap
    return gap
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--raw',action='store_true')
    ap.add_argument('--dump',type=Path)
    args=ap.parse_args()
    if args.raw:
        from lawrank import each
        extra=each(sys.stdin)
    reps=read('law_reps')
    cert=read('gaps')
    extra_cert=read('supp_gaps')
    target=[[1,1,1],[2,2,2],[4,4,4],[9,11,11],[17,33,34],[30,92,129],[48,197,336]]
    for k in range(1,8):
        R=reps[str(k)]
        orbits(k,R)
        counts,blocks,attrs=independent(k,R)
        bad=Counter(v.bit_count() for v,c in zip(R,counts) if c==0)
        if k<7:assert not bad
        else:assert sum(bad.values())==7 and set(bad)=={7,9,11,15}
        print('k',k,len(R),'without a perfect order by edge count',dict(bad),flush=True)
        if args.raw:
            k1,r,D=next(extra)
            assert k==k1 and r==R and list(D)==list(blocks)
            for t,b in blocks.items():assert np.array_equal(b,D[t])
        for l in range(3):
            A=matrix(blocks,l)
            if args.dump:np.savetxt(args.dump/('mat%d%d.txt'%(k,l)),A,fmt='%d',header='%d %d'%A.shape,comments='')
            coll=defaultdict(list)
            for j,r in enumerate(R):coll[A[:,j].tobytes()].append(j)
            pairs=[(R[i],R[j]) for vals in coll.values() for i,j in combinations(vals,2)]
            diff=[(a,b) for a,b in pairs if bool(counts[R.index(a)])!=bool(counts[R.index(b)])]
            if k==7 and l==0:
                assert diff==[(102182,104101)] and counts[R.index(104101)]==24
            elif k==7:assert not pairs
            r=ranklower(A)
            print('   class',l,'rows',len(A),'rank >=',r,'coincident pairs',len(pairs),'crossing',diff,flush=True)
            assert r==target[k-1][l]
            if k<l+4:assert r==len(R)
            if k<=4+l:
                for e in range(comb(k,2)+1):
                    J=[i for i,v in enumerate(R) if v.bit_count()==e]
                    assert ranklower(A[:,J])==len(J)
            for step,pre in [(4,'basis'),(5,'fixed')]:
                if k!=l+step:continue
                Z=read(pre+str(k))
                assert sum(t for _,t in Z[0] if t>0)==([2,4,5] if step==4 else [2,6,3])[l]
                F=np.zeros((len(Z),len(R)),np.int64)
                for i,row in enumerate(Z):
                    v=relation(R,A,row,sum(max(0,u) for _,u in row))
                    if step==5:assert len({q.bit_count() for q,_ in row})==1
                    assert len(v)>0
                    for j,u in v.items():F[i,j]=u
                if step==4:assert ranklower(F)==len(F)==len(R)-r
            queries=['counts'] if k==4+l else []
            if k==7:queries=['counts','all']+['e%d'%j for j in sorted(bad)]
            for t in queries:
                J=[i for i,v in enumerate(R) if not t.startswith('e') or v.bit_count()==int(t[1:])]
                c=[counts[i] if t=='counts' else int(counts[i]==0) for i in J]
                name='%d_%d_%s'%(k,l,t)
                gap=optimal([R[i] for i in J],A[:,J],c,cert.pop(name))
                print('    optimum',name,str(gap) if len(str(gap))<=17 else '%.14g'%float(gap))
            if k==7 and l==2:
                for edges in sorted(bad):
                    J=[i for i,v in enumerate(R) if v.bit_count()==edges]
                    gaps=[]
                    for flag in range(1,8):
                        records=[tuple(attrs[i][j] for j in range(3) if flag&(1<<j)) for i in J]
                        norm=np.array([[int(g==q) for g in records] for q in sorted(set(records))],np.int64)
                        B=np.vstack((A[:,J],norm))
                        gap=optimal([R[i] for i in J],B,[int(counts[i]==0) for i in J],
                                    extra_cert.pop('%d_%d'%(edges,flag)))
                        gaps.append(gap)
                    assert not any(gaps[3:])
                    print('    plus profile, degree, joint (then zeros for maximizer counts)',edges,*map(str,gaps[:3]))
    assert not cert and not extra_cert
    if args.raw:assert next(extra,None) is None
    print('OK. All 49 rational certificates and all critical relations.')
if __name__=='__main__':main()
