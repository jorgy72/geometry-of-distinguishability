"""Reading the histograms and computing rank lower bounds modulo primes."""
from math import factorial,comb
import numpy as np, sys
def each(lines):
    it=iter(lines)
    line=next(it,None)
    while line:
        k,n=map(int,line.split()[1:])
        reps=list(map(int,next(it).split()))
        assert len(reps)==n
        out={}
        line=next(it,None)
        while line and line.startswith('q'):
            a,b,c,ways,d=map(int,line.split()[1:])
            assert ways==comb(k,c)*comb(k-c,b)*comb(k-b-c,a)
            z=np.asarray([list(map(int,next(it).split())) for i in range(n)],np.int64)
            assert z.shape==(n,d+1) and (z.sum(axis=1)==ways).all()
            out[a,b,c]=z.T.copy()
            line=next(it,None)
        assert len(out)==sum(1 for a in range(k+1) for b in range(a,k+1) for c in range(k+1) if a+b+c<=k)
        yield k,reps,out
def mat(data,level):
    a=[w for (i,j,c),v in data.items()
       if level==2 or (level==1 and i==0) or (i+j==0)
       for w in v if w.any()]
    return np.asarray(a,np.int64)
def pivots(X,q=1000003):
    # maintain a list of independent rows, updating by one rank-one step
    A=X.copy()%q
    n,m=A.shape
    order=list(range(n))
    i=0
    rows=[];cols=[]
    for j in range(m):
        z=np.flatnonzero(A[i:,j])
        if len(z)==0:continue
        l=i+int(z[0])
        if l!=i:
            A[[l,i]]=A[[i,l]]
            order[l],order[i]=order[i],order[l]
        rows.append(order[i]);cols.append(j)
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,q)%q
        z=np.flatnonzero(A[i+1:,j])+i+1
        if len(z):
            A[z,j:]=(A[z,j:]-A[z,j,None]*A[i,j:])%q
        i+=1
        if i==n:break
    return rows,cols
if __name__=='__main__':
    for k,r,d in each(sys.stdin):
        for i in range(3):
            A=mat(d,i)
            rows,cols=pivots(A)
            print(k,i,len(r),len(A),len(rows),'kernel at most',len(r)-len(rows),flush=True)
