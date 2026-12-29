"""Recover each coefficient in longitudinal field squared using rational interpolation."""
from fractions import Fraction
from pathlib import Path
import json,os,subprocess,sys
from ising import base
root=Path(__file__).resolve().parents[1]
def interp(y):
    # Newton at 0^2,1^2,... . Accumulate ordinary coefficients.
    out=[Fraction(0)]*len(y);p=[Fraction(1)]
    for k,w in enumerate(y):
        x=k*k
        c=(w-sum(a*x**i for i,a in enumerate(out)))/sum(a*x**i for i,a in enumerate(p))
        for i,v in enumerate(p):out[i]+=c*v
        p=[a-x*b for a,b in zip([0]+p,p+[0])]
    assert all(a.denominator==1 for a in out)
    return [int(a) for a in out]
def read(name,exe):
    E=base()[name]['E']
    text=subprocess.check_output([exe],input=''.join(f'{i} {j}\n' for i,j in E),text=True)
    data={}
    for line in text.splitlines():
        h,l,*c=map(int,line.split())
        assert len(c)==l//2+1
        data[h,l]=c
    assert len(data)==128
    return data
def main(exe):
    a,b=read('yes',exe),read('no',exe)
    # z^0 agrees exactly for every field by the common distribution.
    delta={}
    for l in range(1,17):
        for j in range(l//2+1):
            y=[a[h,l][j]-b[h,l][j] for h in range(8)]
            if not any(y):continue
            assert j>=3
            c=interp(y)
            assert all(v==0 for k,v in enumerate(c) if 2*(k+j)>l)
            delta[l,2*j]={2*k:v for k,v in enumerate(c) if v}
            print(json.dumps(dict(power=l,flips=2*j,coefficients=delta[l,2*j])))
    face=(root/'evidence/face_trace.txt').read_text().splitlines()
    assert len(face)==111
    for row in face:
        r,h,l,c=map(int,row.split())
        assert a[h,l][r//2]-b[h,l][r//2]==c
    t=[json.loads(v) for v in (root/'evidence/ising.jsonl').read_text().splitlines()]
    for h,title in enumerate(['zero_field','unit_field']):
        d=next(e['traces'] for e in t if e.get('diagonal')==title)
        for l in range(6,17):
            assert a[h,l][3]-b[h,l][3]==d.get(str(l),0)
if __name__=='__main__':main(sys.argv[1])
