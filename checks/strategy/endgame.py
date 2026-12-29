"""Last-tag four-group improvement and a full winning lower certificate."""
from pairlast import answer,cut,dense9,small,shared,dense,fold
from corner import corners
from itertools import product
from fractions import Fraction

def play4(trace=False):
    # i∈{0,1,2,3} and tag ∈{0,1}, 13 questions left.
    A,B,C=1,2,3
    score=0
    S=list(product(range(4),range(2),range(512),range(2)))
    for p,rp in enumerate(cut(S,('thin',A,0,1))):
        same,diff=cut(rp,('thin',B,1,1))
        if p:same,diff=diff,same
        # The current pad is p on the ordinary B group, 1-p on A.
        # In this part no marker remains. The whole, positive gate
        # in a common minus flips exactly the ordinary easy rows.
        j=shared(A,B)
        for u,branch in enumerate(cut(diff,('whole',j,0,0))):
            isA=p^u
            main,other=(A,B) if isA else (B,A)
            bulk,thin=cut(branch,('thin',main,2,0))
            if u:bulk,thin=thin,bulk
            x=dense9(thin,dense(other,main))
            assert x==511
            peeled=[]
            for k,label in enumerate([isA]+list(range(3,11))):
                R,F=cut(bulk,('thin',main,label,0))
                if u:R,F=F,R
                assert len(F)==(3 if k==0 else 1)
                peeled.append(small(F,8-k))
                bulk=R
            assert bulk
            got=x+sum(peeled)+1
            score+=got
            if trace:print('different',p,u,x,peeled,'identified',got)
        # On this branch the third test is the remaining tag bit.
        for t,branch in enumerate(cut(same,('t',0,0,0))):
            # co-singleton for t=0, singleton for t=1
            u,v=cut(branch,('thin',C,2,1-t))
            if p:u,v=v,u
            for b,bulk in enumerate([u,v]):
                if not t and b:
                    x=dense9(bulk,dense(C))
                    assert x==511
                    score+=x
                    if trace:print('same',p,t,b,'dense only',x)
                    continue
                assert (t,b) in ((0,0),(1,0),(1,1))
                major=C if t and not b else 0
                peeled=[]
                for k in range(9):
                    c=int(k==0 and major==C)
                    j=major or 4
                    R,F=cut(bulk,('thin',j,3+k,c))
                    if p^int(not major)^c:R,F=F,R
                    assert len(F)==((2 if b else 8) if k==0 else 1)
                    peeled.append(small(F,8-k))
                    bulk=R
                assert bulk
                got=sum(peeled)+1
                score+=got
                if trace:print('same',p,t,b,peeled,'identified',got)
    assert score==3204
    return score

def verify():
    # Ask the upper three tag bits. When nonzero read the last bit
    # as well, then four high bits of i, followed by corner or ordinary.
    # When zero read the four high bits of i. 0000 triggers play4.
    # Otherwise read i1, leaving 12 questions and two possible groups.
    score=14*(60*24+corners())+play4(True)
    score+=sum(fold(A,A+1) for A in range(4,64,2))
    assert score==87732
    print('Winning score',score,Fraction(score,2**20),score/2**20)
if __name__=='__main__':
    assert __debug__
    verify()
