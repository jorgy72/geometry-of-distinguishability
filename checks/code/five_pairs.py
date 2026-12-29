"""Check five nested pair designs, using row scores and exact modular pivots.
Each hexadecimal digit gives a single label's four membership bits, LSB first.
"""
import numpy as np
import itertools, json, sys
from law_check import read
from lawrank import pivots
from pathlib import Path
def answers(k,r,test):
    # Precompute all scores for a labeling by using direct edge weights for
    # every allocation; independent of the mixed-to-induced count identity.
    v=sorted(set(itertools.permutations(int(c,16) for c in test)))
    assert all((i&3) in (0,1,3) and (i>>2) in (0,1,3) for i in v[0])
    e=np.array([(i,j) for j in range(k) for i in range(j)])
    i,j=e.T
    masks=np.array([(np.array(r)>>t)&1 for t in range(len(i))],np.int32)
    def w(b):
        z=np.array(v,np.int32)
        P=z>>b&1;Q=z>>(b+1)&1
        return (P[:,i]*Q[:,j]+Q[:,i]*P[:,j]).astype(np.int32)
    idx=(64*w(0)+w(2))@masks
    block=np.array([np.bincount(row,minlength=4096) for row in idx.T])
    B=block.T
    return B[B.any(axis=1)],len(v)
if __name__=='__main__':
    k=7
    R=read('law_reps')['7']
    B=[]
    for test in ['37dddff','337ddff','337cdff','357cfff','347cdff']:
        A,m=answers(k,R,test);print(test,m,len(A),flush=True)
        B.append(A)
    U=np.vstack(B)
    rows,cols=pivots(U,q=1000003)
    print('rank at least',len(rows),'of',len(R),'by independent enumeration')
    assert len(cols)==len(R)==1044
    if len(sys.argv)>1:np.savez(sys.argv[1],A=U,rows=rows)
