from law_check import *
def twodiag(k,R):
    n=len(R)
    g=np.array(R,np.int64)
    t=np.arange(1<<k,dtype=np.int32)
    h=np.zeros((1<<k,n),np.int32)
    for j in range(k):
        for i in range(j):
            h[(t>>j&t>>i&1)==1]+=(g>>(j*(j-1)//2+i)&1).astype(np.int32)
    D=defaultdict(list)
    for a in range(1<<k):
        x=a.bit_count()
        for b in range(1<<k):
            y=b.bit_count()
            if y>=x:D[(x,y,(a&b).bit_count())].append((a,b))
    blocks=[]
    for (x,y,c),v in sorted(D.items()):
        p,q=np.array(v).T
        z=comb(y,2)+1
        N=(comb(x,2)+1)*z
        idex=h[p]*z+h[q]
        co=np.array([np.bincount(row,minlength=N) for row in idex.T],np.int64)
        blocks.append(co.T[co.any(axis=0)])
    return np.vstack(blocks)

def verify():
    cert=read('two_small')
    for k in (6,7):
        R=read('law_reps')[str(k)]
        A=twodiag(k,R)
        counts,data,attrs=independent(k,R)
        M=matrix(data,2)
        for m in ([7,9,11,15,0] if k==7 else [0]):
            ids=[j for j,v in enumerate(R) if not m or v.bit_count()==m]
            B=A[:,ids]
            B=B[B.any(axis=1)]
            tag='pair%d_%d'%(k,m)
            if m==15:
                assert ranklower(B)==len(ids)
                print(tag,'full rank',len(ids));continue
            c=[int(counts[j]==0) if k==7 else counts[j]for j in ids]
            a=cert.pop(tag)
            gap=optimal([R[j]for j in ids],B,c,a)
            w=a['witness']
            raw=sum((u*M[:,R.index(v)].astype(object)for v,u in w),np.zeros(len(M),dtype=object))
            print(tag,'gap',str(gap)if len(str(gap))<15 else float(gap),'support',len(w),'raw variations',np.count_nonzero(raw))
            if k==7 and m:
                assert not np.any(raw)
    assert not cert
if __name__=='__main__':verify()
