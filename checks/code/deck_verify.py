"""Recount the added observables on the high-gap witnesses.
Use the full orbit of every small graph to build a lookup table, rather than BFS.
"""
from itertools import permutations, combinations
from collections import defaultdict
import numpy as np
from math import comb
import lzma,json,sys
from law_check import read

def classes(l):
    e=[(i,j) for j in range(l) for i in range(j)]
    ref={x:1<<j for j,x in enumerate(e)}
    a=np.array([[ref[tuple(sorted((p[i],p[j])))] for p in permutations(range(l))]
                for i,j in e],dtype=np.int32)
    R=read('law_reps')[str(l)]
    M=np.full(1<<len(e),-1,np.int32)
    for k,v in enumerate(R):
        w=np.zeros(a.shape[1],np.int32)
        for i in range(len(e)):
            if v>>i&1:w+=a[i]
        assert w.min()==v and (M[w]==-1).all()
        M[w]=k
    assert M.min()==0
    return M,len(R)
def gallery(k,G,w,l):
    lookup,d=classes(l)
    x=np.array(G,np.int64)
    H=np.zeros((len(G),d),np.int32)
    for S in combinations(range(k),l):
        masks=np.zeros(len(G),np.int32)
        for j,b in enumerate(S):
            for i,a in enumerate(S[:j]):
                masks|=((x>>(b*(b-1)//2+a)&1)<<(j*(j-1)//2+i)).astype(np.int32)
        H[np.arange(len(G)),lookup[masks]]+=1
    assert (H.sum(axis=1)==comb(k,l)).all()
    z=np.array(w,dtype=object)@H.astype(object)
    print('deck',l,'types',d,'differing',np.count_nonzero(z))
    return not z.any()
def profiles(k,G):
    x=np.array(G,np.int64)
    e=np.zeros((1<<k,len(x)),np.int16)
    t=np.arange(1<<k,dtype=np.int32)
    for b in range(k):
        for a in range(b):e[t>>a&t>>b&1==1]+=(x>>(b*(b-1)//2+a)&1).astype(np.int16)
    best=[];ties=[]
    for c in range(k+1):
        C=e[[i for i in t if int(i).bit_count()==c]]
        best.append(C.max(axis=0))
        ties.append((C==best[-1]).sum(axis=0))
    deg=e[-1]-e[[(1<<k)-1-2**i for i in range(k)]]
    deg.sort(axis=0)
    return [list(map(tuple,np.array(u).T)) for u in [best,deg,ties]]
def check(k,file,modes):
    with lzma.open(file,'rt') as f:G,w=zip(*json.load(f))
    assert sum(w)==0 and min(w)<0<max(w)
    best,deg,ties=profiles(k,G)
    for c,name,items in [('p','maximum',best),('d','degree',deg),('t','ties',ties),('j','joint',list(zip(best,deg)))]:
        sums=defaultdict(int)
        for x,a in zip(items,w):sums[x]+=a
        count=sum(bool(a) for a in sums.values())
        print(name,len(sums),'differing',count)
        if c in modes:assert count==0
        if '!' in modes and c=='t':assert count==677
    for i in range(5,8):
        v=gallery(k,G,w,i)
        if str(i) in modes:assert v
        if '!' in modes and i==7:assert not v
    print('OK',modes)
if __name__=='__main__':check(int(sys.argv[1]),sys.argv[2],sys.argv[3])
