"""Exact Bayes success optima under exchangeability and equal prior odds.
Run two_induced.cpp first. An adaptive strategy observes only one answer before
choosing the second query. Sizes and intersection are all that matter.
"""
from fractions import Fraction as F
from math import comb
from collections import defaultdict
import sys,json
def solve(k,stream):
    S=int(next(stream));cols={}
    for line in stream:
        if line.startswith('q'):
            i,j,c,w=map(int,line.split()[1:])
            assert w==comb(k,i)*comb(i,c)*comb(k-i,j-c)
            cols[i,j,c]=(w,{})
        else:
            a,b,n=map(int,line.split())
            cols[i,j,c][1][a,b]=n
    assert len(cols)==sum(1 for i in range(k+1)for j in range(i,k+1)for c in range(max(0,i+j-k),i+1))
    full={}
    for (i,j,c),(w,D) in cols.items():
        full[i,j,c]=(w,D)
        full[j,i,c]=(w,{(b,a):v for (a,b),v in D.items()})
    result={}
    for mode in ['direct','complement']:
        sizes=defaultdict(list)
        for (i,j,c),(w,D) in sorted(full.items()):
            TV0=sum(max(v,0) for v in D.values())
            q=F(TV0,w*S)
            cond=defaultdict(int)
            rows=defaultdict(int)
            for (a,b),v in D.items():
                if v>0:cond[a]+=v
                rows[a]+=v
            assert all(t==0 for t in rows.values())
            s=max(i,j) if mode=='direct' else k-min(i,j)
            u=i+j-c if mode=='direct' else k-c
            sizes[i].append((j,c,q,s,u,{a:F(t,w*S) for a,t in cond.items()}))
        def best(limit,which):
            fixed=(F(),0,0,0)
            adaptive=(F(),0,{})
            for i,L in sizes.items():
                f={}
                for j,c,q,s,u,h in L:
                    if (s if which=='max' else u)>limit:continue
                    if q>fixed[0]:fixed=(q,i,j,c)
                    for a,v in h.items():
                        if a not in f or f[a][0]<v:f[a]=(v,j,c)
                y=sum((a[0] for a in f.values()),F())
                if y>adaptive[0]:adaptive=(y,i,{a:[j,c] for a,(_,j,c) in sorted(f.items())})
            assert adaptive[0]>=fixed[0]
            return dict(fixed=str((fixed[0]+1)/2),fixed_design=fixed[1:],
                       adaptive=str((adaptive[0]+1)/2),adaptive_design=adaptive[1:])
        result[mode]={}
        for which in ['max','union']:
            z=[best(l,which) for l in range(k+1)]
            result[mode][which]=z
            print(mode,which,'min',next((j for j,x in enumerate(z) if F(x['fixed'])>F(1,2)),None),
                 'optima',*(float(F(z[-1][name]))for name in ('fixed','adaptive')),z[-1]['fixed_design'],z[-1]['adaptive_design'][0],file=sys.stderr)
    return result
if __name__=='__main__':
    json.dump(solve(int(sys.argv[1]),sys.stdin),sys.stdout,separators=(',',':'))
