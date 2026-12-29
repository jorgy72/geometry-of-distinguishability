"""Bayes-optimal two value queries under one hidden uniform relabeling."""
from collections import Counter,defaultdict
from fractions import Fraction
from math import comb, factorial
from ising import base,induced
import json

def analyze(obj):
    n=obj['n'];f=induced(n,obj['E'])
    result=defaultdict(Counter)
    bags=defaultdict(list)
    for S,x in enumerate(f):bags[S.bit_count()].append((S,x))
    # Every query on >n/2 vertices can be simulated by its complement
    # under regularity. The identity preserves named overlap information.
    for a in range(0,n//2+1):
        for b in range(0,n//2+1):
            for S,x in bags[a]:
                for T,y in bags[b]:
                    result[a,b,(S&T).bit_count()][x,y]+=1
    return result

def main():
    P=base();n=11
    Y=analyze(P['yes']);N=analyze(P['no'])
    assert Y.keys()==N.keys()
    by_first=defaultdict(dict);fixed=[]
    for (a,b,c),y in sorted(Y.items()):
        z=N[a,b,c]
        den=comb(n,a)*comb(a,c)*comb(n-a,b-c)
        assert sum(y.values())==sum(z.values())==den
        scores=set(u for u,v in y)
        assert scores==set(u for u,v in z)
        total=0
        for x in scores:
            tab=Counter({v:t for (u,v),t in y.items() if u==x})
            alt=Counter({v:t for (u,v),t in z.items() if u==x})
            assert sum(tab.values())==sum(alt.values())
            raw=sum((tab-alt).values())
            total+=raw
            adv=Fraction(raw,den)
            old=by_first[a].get(x)
            if old is None or adv>old[0]:
                by_first[a][x]=(adv,b,c,sorted(tab.items()),sorted(alt.items()))
        fixed.append((Fraction(total,den),a,b,c))
    adapt=[(sum(w[0] for w in entry.values()),a) for a,entry in by_first.items()]
    best,a=max(adapt)
    assert best>=max(fixed)[0]
    print(json.dumps(dict(fixed_top=[[str(v),i,j,k] for v,i,j,k in sorted(fixed,reverse=True)[:10]],
        adaptive=[[str(t),a] for t,a in sorted(adapt)],first=a,best_TV=str(best),
        balanced_accuracy=str((1+best)/2),
        branching={x:[str(v),b,c,f,g] for x,(v,b,c,f,g) in by_first[a].items()})))
if __name__=='__main__':main()
