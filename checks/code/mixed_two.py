"""Replay the four paired-plus-single certificates without an LP solver."""
import numpy as np
from law_check import independent, matrix, optimal, read
from two_small import twodiag


def main():
    cert = read("mixed_two")
    for n in (6, 7):
        reps = read("law_reps")[str(n)]
        counts, blocks, _ = independent(n, reps)
        paired = twodiag(n, reps)
        target = counts if n == 6 else [int(x == 0) for x in counts]
        for level in (2, 1):
            data = np.vstack([paired, matrix(blocks, level)])
            key = f"mixF{n}_{level}"
            result = optimal(reps, data, target, cert.pop(key))
            print(key, "gap", str(result) if len(str(result)) < 30 else float(result))
    assert not cert


if __name__ == "__main__":
    main()
