"""Verify the two proposed designs with the v0.1.1 graph generator and GMP."""

import subprocess
import sys
from pathlib import Path

repo = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
src = repo / "checks" / "code"
sys.path.insert(0, str(src))
import tempfile

import numpy as np
from complement import pair_columns
from design import design_matrix, nested, orbits, pivots, rational_rank, read

cases = ["17ccfff 337ddff 377cdff 37dddff", "337cdff 337dfff 377cdff 377ddff"]
reps = read("law_reps")["7"]
orbits(7, reps)
l, r = pair_columns(reps)
with tempfile.TemporaryDirectory() as tmp:
    binary = Path(tmp) / "rank"
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            src / "law_ranks.cpp",
            "-lgmpxx",
            "-lgmp",
            "-o",
            binary,
        ],
        check=True,
    )
    for des in cases:
        assert all(nested(w) for w in des.split())
        M = design_matrix(des.split(), reps)
        print("matrix", M.shape, flush=True)
        total = 0
        for s in [-1, 1]:
            H = M[:, l] + s * M[:, r]
            # Complementation reverses both answers and may change the sign of the row.
            H = np.unique(
                H * np.sign(H[np.arange(len(H)), np.argmax(H != 0, axis=1)])[:, None],
                axis=0,
            )
            mod = [len(pivots(H, q=p)[1]) for p in [1000003, 1299709]]
            print("odd" if s < 0 else "even", "mod 1000003, 1299709", mod, flush=True)
            rank = rational_rank(H, binary)
            print("exact rank", rank, flush=True)
            total += rank
        print("Rational rank", total, "nullity", 1044 - total, flush=True)
        assert total == 1035
    # A single nested question occupies the low two bits. The other
    # question is constantly zero. Stacking two of these blocks reveals
    # only the separate laws, never their joint distribution.
    singles = [
        "0" * (7 - m) + "1" * (m - n) + "3" * n for m in range(8) for n in range(m + 1)
    ]
    all_rows = design_matrix(singles, reps, False)
    for idx, des in enumerate(cases):
        base = design_matrix(des.split(), reps, False)
        options = [
            ("all 36 singles", all_rows, [1038, 1044][idx]),
            (
                "best single",
                design_matrix([["0011133", "0111333"][idx]], reps, False),
                [1037, 1043][idx],
            ),
        ]
        if idx == 1:
            options.append(
                (
                    "two separate singles",
                    design_matrix(["0111333", "0011133"], reps, False),
                    1044,
                )
            )
        for label, extra, want in options:
            m = np.vstack([base, extra])
            result = 0
            for sign in [-1, 1]:
                block = m[:, l] + sign * m[:, r]
                block = np.unique(
                    block
                    * np.sign(
                        block[np.arange(len(block)), np.argmax(block != 0, axis=1)]
                    )[:, None],
                    axis=0,
                )
                result += rational_rank(block, binary)
            print("Design", idx + 1, label, "rational rank", result, flush=True)
            assert result == want
