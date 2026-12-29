"""A dimension-two covering certificate for a paired tanh recurrence.

Pure integer computations. (p,q) are magnitudes in the positive and
negative copies. Centers are stored as p,q, radii as u on (p-q)/2, v on
(p+q)/2. Words read from left to right run *backwards*.
"""
from fractions import Fraction as F
from math import lcm
Q=10**12
R=10**6
W=Q//R
D=45045
tiles=[(0,3,0,1,118),(3,5,0,1,137),(5,6,0,1,17),(6,7,0,1,17),
       (7,9,0,1,145),(0,9,1,5,0),(9,12,0,1,33),(12,14,0,1,238),
       (14,16,0,1,35),(9,16,1,5,0)]
def word(v):
    n=v+2
    return [1 if n>>j&1==0 else -1 for j in range(n.bit_length()-1)]
def text(v):
    return ''.join('+' if s>0 else '-' for s in word(v))
def poly(x):
    return sum((D//j)*x**j*Q**(15-j) for j in range(1,16,2))//(D*Q**14)
def undo(x,s):
    return ((poly(x)-s*(Q//1000))*50)//51
def half(info,s):
    p,q,u,v=info
    assert min(p,q)-u-v>=220000*W and max(p,q)+u+v<=260000*W
    # Local half-difference of derivative bounds at intermediate points
    # in the two mean-value formulas, rounded up.
    B=(3*(abs(p-q)+2*u+2*v)+9)//10
    def rad(a,b):return (1055*a*Q+1000*b*B)//(1000*Q)+201
    r=(undo(p,s),undo(q,-s),rad(u,v),rad(v,u))
    p,q,u,v=r
    assert min(p,q)-u-v>=220000*W and max(p,q)+u+v<=260000*W
    return r
def reverse(info,ss):
    for s in ss:
        info=half(half(info,s),0)
    return info
def make(m1,m2,g1,g2):
    return ((g1+g2+m1+m2)*W//2,(g1+g2-m1-m2)*W//2,
            (m2-m1)*W//2,(g2-g1)*W//2)
def check(info):
    p,q,u,v=info
    a=2*1200*W-abs(p-q)-2*u
    b=p+q-2*v-2*240609*W
    c=2*240619*W-p-q-2*v
    # clearance >= 10^-9 on each of m and g
    assert min(a,b,c)>=Q//(5*10**8)
    return [z//2000 for z in (a,b,c)]
def run():
    assert D==lcm(*range(1,16,2))
    x=F(26,100); h=F(51,50)
    assert x**17/(1-x*x)+2*F(1,Q)<F(2,10**10)
    assert 1/(h*(1-x*x))<F(1055,1000)
    assert 2*x/(h*(1-x*x)**2)<F(3,5)
    # At endpoints of I use poly as a lower bound on atanh, enlarged
    # by 2e-10 as upper bound. b and both two-step maps preserve I.
    lo=220000*W;hi=260000*W
    assert (poly(lo)+200)*50<=lo*51
    assert poly(hi)*50>=hi*51
    assert undo(lo,-1)+200<220500*W and undo(220500*W,0)+200<lo
    assert undo(hi,1)>259500*W and undo(259500*W,0)>hi
    assert poly(lo)+200<Q//4<poly(hi)
    assert h*(1-F(22,100)**2)<F(971,1000)
    print('m index (75 micro-units), g index (2 micro-units above 240609), inverse word,')
    print('clearances from m sides, lower g, upper g, rounded down to nano-units')
    for i in range(16):
        for j in range(5):
            assert sum(a<=i<b and c<=j<d for a,b,c,d,w in tiles)==1
    a=[]
    for i,j,c,d,w in tiles:
        box=make(75*i,75*j,240609+2*c,240609+2*d)
        z=check(reverse(box,word(w)))
        print(i,j,c,d,text(w),*z)
        a+=z
    print('least',min(a))
    # Simultaneously attain contributions m +/- g on both phases.
    z=make(-500,500,240614,240615)
    for j in [1,2]:
        z=half(z,0)
        print('inverse target, steps',j,*check(z))
    print('PASS')
if __name__=='__main__':
    assert __debug__
    run()
