"""One remaining direction for two induced distributions plus all single pair laws."""
from two_small import *
from itertools import combinations_with_replacement
def replay():
    z=read('mixed_two')['mixF6_2'];R=read('law_reps')['6']; C,V,_=independent(6,R)
    w=relation(R,matrix(V,2),z['witness'],26)
    M=np.vstack([twodiag(6,R),matrix(V,2)])
    wt=np.array([w.get(i,0)for i in range(len(R))])
    assert wt.sum()==0 and sum(abs(wt))==52 and (M@wt==0).all() and 1 in wt
    assert ranklower(M)==155==len(R)-1
    assert sum(wt*C)==14
    # Compute tables just on nonzero support, averaging over all labelings.
    g=np.array([v for v,x in z['witness']],dtype=np.int32)
    b=np.array([x for v,x in z['witness']],dtype=np.int32)
    i,j=np.array([(i,j) for j in range(6)for i in range(j)]).T
    p=np.array(list(permutations(range(6))))
    a=(g>>np.arange(len(i))[:,None])&1
    def score(x,y):
        s=x>>p&1;t=y>>p&1
        return (s[:,i]*t[:,j]+s[:,j]*t[:,i])@a
    # One extra binary indicator on a common labeling.
    # U=0123, P=045, Q=4.  Sign is fixed by the stored witness.
    event=(score(15,15)==6)&(score(49,16)==1)
    delta=sum(int(q)*int(c) for q,c in zip(event.sum(axis=0),b))
    assert delta==-240
    print('rank 155/156, primitive support 46, mass 26, delta 14, event diff',delta)
    # Check all ways of dividing six vertices into two disjoint supports.
    # The supports of any useful questions have size at least two.
    checks=0
    for n in (2,3):
        for left in combinations_with_replacement([1,2,3],n):
            for right in combinations_with_replacement([1,2,3],6-n):
                x=left+tuple(0 for _ in right)
                y=tuple(0 for _ in left)+right
                def response(t):
                    return score(sum(2**i for i,v in enumerate(t) if v&1),
                                 sum(2**i for i,v in enumerate(t) if v&2))
                vals=64*response(x)+response(y)
                ix=vals.ravel()
                D=np.zeros(2048,dtype=np.int64)
                np.add.at(D,ix,np.tile(b,len(p)))
                assert not D.any()
                checks+=1
    assert checks==190
    print('all disjoint pairs annihilated')
if __name__=='__main__':replay()
