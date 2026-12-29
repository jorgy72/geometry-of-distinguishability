"""Count shape supports and bound the rank of any three unrestricted query pairs.
Use a scratch folder. The first argument is the compiled law_ranks.cpp executable.
"""
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import subprocess,sys, tempfile
import numpy as np
from law_check import read
def upper(t):
    # Base 64 packs score pairs. The upper word counts edges.
    s={0}
    for j,b in enumerate(t):
        for a in t[:j]:
            q=4096
            for shift in (0,2):
                x,y=a>>shift,b>>shift
                q+=(((x&1)*(y>>1&1)) + ((y&1)*(x>>1&1)))*(64 if shift==0 else 1)
            s|={r+q for r in s}
    L={u%4096 for u in s if 7<=u//4096<=14}
    if tuple(sorted((v%4)*4+v//4 for v in t))==t:
        L={min(u,(u%64)*64+u//64) for u in L}
    return len(L)
def answer(R,t):
    p=np.array(sorted(set(permutations(t))),np.int32)
    i,j=np.array([(i,j)for j in range(7)for i in range(j)]).T
    def w(b):
        P=p>>b&1; Q=p>>(b+1)&1
        return P[:,i]*Q[:,j]+Q[:,i]*P[:,j]
    g=(np.array(R,np.int32)>>np.arange(len(i))[:,None].astype(np.int32))&1
    a=(w(0)*64+w(2))@g
    if tuple(sorted((c%4)*4+c//4 for c in t))==t:
        a=np.minimum(a,(a%64)*64+a//64)
    H=np.array([np.bincount(y,minlength=4096)for y in a.T],np.int32).T
    return H[H.any(axis=1)]
def main(path):
    R=[v for v in read('law_reps')['7'] if 7<=v.bit_count()<=14]
    assert len(R)==882
    found=[]
    n=0
    def actions(t):
        for b in range(8):
            def rev(x,a):
                return (x%2*2+x//2) if b&(1<<a) else x
            yield tuple(sorted(rev(c%4,0)*(4 if b&4 else 1)+
                               rev(c//4,1)*(1 if b&4 else 4) for c in t))
    for t in combinations_with_replacement(range(16),7):
        if t!=min(actions(t)):continue
        n+=1
        r=upper(t)
        if r>290:found.append((r,t))
    print('Orbit representatives',n,'above 290',len(found),flush=True)
    assert n==23730 and len(found)==8
    cap=[290]*3
    with tempfile.TemporaryDirectory()as d:
        for r,t in sorted(found,reverse=True):
            A=answer(R,t)
            assert A.shape==(r,len(R))
            f=Path(d)/'r.txt'
            np.savetxt(f,A,fmt='%d',header='%d %d'%A.shape,comments='')
            out=subprocess.check_output([path,str(f)],text=True).splitlines()[-1]
            assert out.startswith('rank ')
            z=int(out.split()[1]);cap.append(z)
            print(''.join('%x'%v for v in t),r,z,flush=True)
    u=sum(sorted(cap)[-3:])
    print('Three-pair rank on the central edge counts at most',u,'of',len(R))
    assert u==878<len(R)
if __name__=='__main__':main(sys.argv[1])
