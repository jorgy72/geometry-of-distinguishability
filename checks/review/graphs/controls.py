"""Independent control using the public design checker at Opus's third prime."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(sys.argv[1]).resolve() / "checks/code"))
from complement import pair_columns
from design import FIVE, FOUR, design_matrix, pivots, read

p = 2147483629
assert all(p % i for i in range(2, int(p**0.5) + 1)) and p * p < 2**63
reps = read("law_reps")["7"]
l, r = pair_columns(reps)
for words in [FOUR, FIVE]:
    m = design_matrix(words, reps, False)
    a, b = (len(pivots(m[:, l] + s * m[:, r], q=p)[0]) for s in (-1, 1))
    print(" ".join(words), p, a, b, a + b)
    assert a == b == 522
