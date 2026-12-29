"""Strict eight-vertex separation. Feed wide_laws 8 on stdin.
Optional --second recount uses independent Python subset scores at all masks.
"""
import argparse,sys,math
from itertools import permutations
from lawrank import each,mat,np
from law_check import read,independent

def count(n):
    # Burnside on edge subsets.
    offset=0
    for s in permutations(range(n)):
        unseen={(i,j) for j in range(n) for i in range(j)}
        c=0
        while unseen:
            c+=1
            x,y=next(iter(unseen))
            while (x,y) in unseen:
                unseen.remove((x,y))
                x,y=sorted((s[x],s[y]))
        offset+=1<<c
    assert offset%math.factorial(n)==0
    return offset//math.factorial(n)

def orders(n,v):
    adj=[0]*n
    for j in range(n):
        for i in range(j):
            if v>>(j*(j-1)//2+i)&1:
                adj[i]|=1<<j
                adj[j]|=1<<i
    # Reverse DP: delete in order of nonincreasing cardinality.
    e=[0]*(1<<n)
    best=[0]*(n+1)
    for i in range(1,1<<n):
        e[i]=e[i&(i-1)]+(i&adj[(i&-i).bit_length()-1]).bit_count()
        b=i.bit_count()
        best[b]=max(best[b],e[i])
    val=[0]*(1<<n)
    val[-1]=1
    for i in reversed(range(1,1<<n)):
        if not val[i]:continue
        b=i.bit_count()-1
        for j in range(n):
            if i>>j&1 and e[i^(1<<j)]==best[b]:val[i^(1<<j)]+=val[i]
    return val[0]
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--second',action='store_true')
    args=p.parse_args()
    k,reps,d=next(each(sys.stdin))
    assert k==8 and len(reps)==count(8)==12346
    assert len(set(reps))==12346 and min(reps)==0 and max(reps)<2**28
    M=mat(d,2)
    assert M.shape==(1381,12346)
    assert len(set(v.tobytes() for v in M.T))==len(reps)
    c=[orders(k,r) for r in reps]
    if args.second:
        cc,dd,_=independent(k,reps)
        assert cc==c and list(d)==list(dd)
        for q in d:assert np.array_equal(dd[q],d[q])
        print('Independent recount agrees for every count and column.')
    assert c.count(0)==151
    z=read('eight_separator')
    assert len(z)==len(M) and sum(abs(t) for t in z)*int(M.max())<2**63-1
    score=np.array(z,dtype=np.int64)@M
    a=score[np.array(c)>0]
    b=score[np.array(c)==0]
    print('Perfect',len(a),int(a.min()),int(a.max()))
    print('Imperfect',len(b),int(b.min()),int(b.max()))
    assert a.max()<0<b.min()
    print('OK. No pair of laws supported entirely on opposite sides.')
