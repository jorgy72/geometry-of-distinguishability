"""Generate just the permutation certificate for Diamonds.lean.
The Lean proof checks both inverse identities and all scores independently.
"""
from pathlib import Path
import sys
from ising import base,induced
def table():
    Q=base()
    def sort(side):
        f=induced(11,Q[side]["E"])
        return sorted(range(2048),key=lambda x:(x.bit_count(),f[x]))
    f,g=sort("yes"),sort("no")
    def invert(h):
        v=[0]*2048
        for i,x in enumerate(h):v[x]=i
        return v
    def perm(a,b):
        idx=invert(a)
        return f'0x{sum(b[idx[x]]<<(11*x) for x in range(2048)):X}'
    return f'def there : ℕ := {perm(f,g)}\n\ndef back : ℕ := {perm(g,f)}\n'
if __name__=='__main__':
    if '--emit' in sys.argv:print(table())
    else:
        assert table() in (Path(__file__).resolve().parents[2]/'Geometry'/'Diamonds.lean').read_text()
        print("Diamonds permutation certificate matches.")
