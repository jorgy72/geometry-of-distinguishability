"""Finite verification of an eventual slope, propagated by induction.

For each of the three subproblems, a unit of depth can gain at most
one leaf per ordinary path after depth 13. This file certifies the
starting inequalities, including strict slack in the binary caps.
"""
from certify import F,H,B,U,full,size
from itertools import product
from fractions import Fraction

def check():
    level=13
    count=0
    peaks=[0,0,0]
    for a,b,w in product(range(65),range(2),range(-1,2)):
        S=(a,b,w)
        g=size(S)
        if g>64:continue
        for l in range(5):
            n=1<<l; volumes=(g,g*n,g*n-a-b)
            for r in (False,True):
                def values(d):return F(d,S),full(d,l,S),H(d,l,S,r)
                left,right=values(level),values(level+1)
                count+=1
                for i,(x,y,M) in enumerate(zip(left,right,volumes)):
                    assert x<2**level and y<=x+M and M<2**level,(S,l,r,i,x,y,M)
                    peaks[i]=max(peaks[i],x)
    print('Base bound verified simultaneously for',count,'signatures.')
    print('Depth-13 maxima F, full, H',peaks,'vs cap',1<<level)
    # B and U call the fixed-pad functions at d>=m.
    for m in range(6,16):
        d=m+11
        calc=66434+U(6,4,1,m)
        assert calc==87732+1922*(d-20)
        print('Depth',d,'upper',calc)
    assert 87732+1922*499==1046810
    assert 87732+1922*500>2**20
    print('Depth 519 linear upper only',1046810,'of',2**20)
    print('Depth 520 full identification. Cost savings of the interleaved policy at 20:',
          87732-87670,'extra correct states.')
if __name__=='__main__':
    assert __debug__
    check()
