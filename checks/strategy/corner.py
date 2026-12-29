"""Full scoring of an improved, address-aware B strategy.

For each of 15 tag values, four of the 64 groups are interrogated jointly.
A hidden pad is eliminated by comparing against the first answer.
No dependence of an action on an unknown state.  Singleton leaves in
small separated branches are resolved by asking the first separating test.
"""
from itertools import combinations,product
from collections import Counter
from fractions import Fraction as Fr
from million import symp,n,w
TAGS=range(w)
WILD=0
ROWS=tuple(product(range(4),range(n+1),(0,1)))
def ask(row,q):
    i,x,z=row
    j,l,c=q
    if j==0:return z
    if j==-1:return (i>>l)&1
    return z^(x==n or ((i==0 or i==j) and (c^(x==l))))
def split(rr,q):
    R,S=[],[]
    for row in rr:
        (R,S)[ask(row,q)].append(row)
    return R,S

def peels(b,c): # after q1,q2,q3, target exceptional leaves on first peeling step
    return {(0,0):(3,3,1),(0,1):(3,3,0),(1,0):(2,0,0),(1,1):(1,1,0)}[b,c]
def plan(b,c):
    first=peels(b,c)
    major=(3,0,2,1)[2*b+c]
    probes=[first]+[(major or 1,k,k%2) for k in range(4,12)]
    return major,probes

def separate(rows,depth):
    if not rows:return 0
    if len(rows)==1:return 1
    assert depth>0
    # The list can be traversed with ≤size−1 tests, all known in advance.
    i,x,z=rows[0]
    j,y,t=rows[1]
    if i!=j:q=(-1,0 if (i^j)&1 else 1,0)
    elif z!=t:q=(0,0,0)
    else:q=(i or 1,x if x!=n else y,int(x==n or y==n))
    R,S=split(rows,q)
    assert R and S
    return separate(R,depth-1)+separate(S,depth-1)

def corners():
    ret={}
    for a,ra in enumerate(split(ROWS,(1,0,1))):
        for b,rb in enumerate(split(ra,(2,1,1))):
            # b relative to a
            B=b^a
            for c,rc in enumerate(split(rb,(2 if B else 3,2,0))):
                C=c^a
                major,queries=plan(B,C)
                # Bulk labels surviving after 3 questions have i=major.
                rest=rc
                ng=0
                side=[]
                for k,q in enumerate(queries):
                    H,J=split(rest,q)
                    # larger side was chosen offline from all rows still possible
                    if len(H)<len(J):H,J=J,H
                    if k==0:assert all(i==major and x!=n for i,x,z in H)
                    assert len(J)>0 and (k==0 or len(J)==1)
                    side.append(len(J))
                    ng+=separate(J,len(queries)-k-1)
                    rest=H
                ng+=1
                print('first',a,'relative',B,C,'ordinary group',major,'small branches',side,
                      'unresolved',len(rest),'correct',ng)
                ret[a,B,C]=ng
    assert [ret[a,B,C] for a,B,C in product(range(2),repeat=3)]==[17,11,11,12]*2
    return sum(ret.values())

def verify():
    s=corners()
    # With t≠0 basic play reads the 4 high i bits, entering a corner for 0000.
    # For all other prefixes the last 2 bits identify a regular group.
    # Each of the 60 other addresses gets the same ten singleton panel.
    hard=[];easy=[]
    for i,t in product(range(64),TAGS):
        if t and i<4:continue
        if t or i==0:
            hist=Counter(tuple(ask((1,x,z),(1,k,k%2)) for k in range(10))
                         for x,z in product(range(n+1),range(2)))
            assert len(hist)==24
            hard.append(len(hist))
        else:
            # dense bit readings after pad in any one minus channel
            j=next(j for j in range(1,64) if symp(i,j))
            assert j!=i
            hist=Counter((z,tuple(z^((x>>k)&1) for k in range(9)))
                         for x,z in product(range(n+1),range(2)))
            assert len(hist)==1024
            easy.append(len(hist))
    assert (len(hard),len(easy))==(901,63)
    best=15*s+sum(hard)+sum(easy)
    print('known tag corner',s,'full score',best,Fr(best,2**20),best/2**20)
    assert best==87666

if __name__=='__main__':
    assert __debug__
    verify()

def zero_response(row,q):
    i,x,z=row
    j,l,c=q
    if j==-2:
        # Dense test with positive sign, any ordinary bit of the label
        return z^(x==n or (symp(i,c) and (x>>l)&1))
    return ask(row,q)

def zero_corner():
    def cut(rr,q):
        H,J=[],[]
        for row in rr:(H,J)[zero_response(row,q)].append(row)
        return H,J
    def dense_count(rr,i):
        ch=next(j for j in range(1,64) if symp(i,j))
        enc={tuple(zero_response(r,(-2,k,ch)) for k in range(9)) for r in rr}
        assert len(enc)==len(rr)
        return len(rr)
    score=0
    for p,rp in enumerate(cut(ROWS,(1,0,1))):
        same,other=cut(rp,(2,1,1))
        if p:same,other=other,same
        # In 'other' i=0,1 answer the high low-order bit as zero.
        left,right=cut(other,(-1,1,0))
        score+=dense_count(left,1)+dense_count(right,2)
        bulk,rest=cut(same,(3,2,1))
        if p:bulk,rest=rest,bulk
        score+=dense_count(rest,3)
        known=0
        for k in range(3,12):
            X,Y=cut(bulk,(4,k,0))
            if len(X)<len(Y):X,Y=Y,X
            assert len(Y)==(8 if k==3 else 1)
            known+=separate(Y,11-k)
            bulk=X
        score+=known+1
        print('tag zero branch',p,'sizes',len(left),len(right),len(rest),known+1)
    assert score==3100
    return score
if __name__=='__main__':
    t0=zero_corner()+60*1024
    s=15*(60*24+102)+t0
    assert t0==64540 and s==87670
    print('Tag-first score',s,Fr(s,2**20),s/2**20)
