"""Small-order minimality certificate independent of the graph generator.
Given purported reps for degrees through half, verify no duplicates, count
each orbit, and match an independent recurrence for labelled graphs. Repeat
for complements when collecting signatures. All comparisons are exact.
"""
from graphs import *
from pathlib import Path
root=Path(__file__).resolve().parents[1]

@lru_cache(None)
def labeled(degrees):
    if not degrees:return 1
    d=degrees[0]
    if d>=len(degrees) or degrees[-1]<0 or sum(degrees)%2:return 0
    if d==0:return 1
    # Neighbors of this one labelled vertex, including all multiplicities.
    return sum(labeled(tuple(sorted((a-(i in subset) for i,a in enumerate(degrees[1:])),reverse=True)))
               for subset in combinations(range(len(degrees)-1),d))

def mappings(A,B):
    n=len(A)
    if not any(map(sum,A)):return factorial(n) if not any(map(sum,B)) else 0
    def go(groups):
        if not groups:return 1
        left,right=min(groups,key=lambda g:len(g[0]))
        i=left[0]; total=0
        for j in right:
            ns=[]
            for l,r in groups:
                for x in [0,1]:
                    u=[p for p in l if p!=i and A[i][p]==x]
                    v=[p for p in r if p!=j and B[j][p]==x]
                    if len(u)!=len(v):break
                    if u:ns.append((u,v))
                else:continue
                break
            else: total+=go(ns)
        return total
    return go([(list(range(n)),list(range(n)))])

def census():
    data={}
    for code in (root/'data/regular-through-10.g6').read_text().splitlines():
        n,E=decode(code)
        d,=set(map(sum,adj(n,E)))
        assert 2<=n<=10 and 2*d<=n-1
        data.setdefault((n,d),[]).append(code)
    counts=[]
    for n in range(2,11):
        for d in range((n-1)//2+1):
            records=data.get((n,d),[])
            freq=0;seen={}
            for code in records:
                _,E=decode(code)
                A=adj(n,E)
                key=tuple(charpoly(n,E))
                arr=seen.setdefault(key,[])
                assert all(not mappings(A,B) for B in arr)
                arr.append(A)
                aut=mappings(A,A)
                assert aut and factorial(n)%aut==0
                freq+=factorial(n)//aut
            assert freq==labeled((d,)*n)
            invs=[0,1] if d*2!=n-1 else [0]
            for flip in invs:
                # Only the first appearance of spectrum or histogram suffices.
                prev={}; diff=[False]*4; count=0
                for code in records:
                    _,E=decode(code,flip)
                    _,h,g,U=family(n,E)
                    answer=bool(best_chains(U)[0]);count+=answer
                    D=tuple(tuple(sorted(x.items())) for x in h)
                    cp=tuple(charpoly(n,E))
                    for j,key in enumerate([tuple(g),tuple(g+list(map(len,U))),D,(D,cp)]):
                        base=prev.setdefault((j,key),answer)
                        diff[j]|=base!=answer
                assert not diff[1] and not diff[2] and not diff[3]
                if n<8:assert not diff[0]
                if records:counts.append([n,d if not flip else n-d-1,len(records),freq,count,int(diff[0])])
    return sorted(counts)


def main():
    assert __debug__
    counts=census()
    for n,(num,good,lab) in enumerate([
        (2,2,2),(2,2,2),(4,4,8),(3,3,14),(8,8,172),(6,5,932),
        (22,20,45936),(26,22,1084414),(176,133,155862512)
    ],2):
        rows=[r for r in counts if r[0]==n]
        assert tuple(sum(row[j] for row in rows) for j in (2,4,3))==(num,good,lab)
    assert sum(r[2] for r in counts)==249
    print('Census through 10 vertices agrees in all 249 regular classes.')


if __name__=='__main__':
    main()
