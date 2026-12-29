"""Reconstruct the two seven-vertex populations from four words and four zero coordinates.

The default run compares exact weights to the archived example. Use --emit to
write the JSON on stdout without reading any precomputed population weights.
"""
import argparse
from itertools import permutations
import json
from math import gcd
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

from design import FIVE, design_matrix, rational_rank
from law_check import orbits, read

ZERO = (36208, 39585, 102176, 104096)
HERE = Path(__file__).resolve().parent
EXAMPLE = HERE.parent / "examples/complement.json"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def pair_columns(reps):
    """Orient each orbit pair by the smaller canonical graph mask."""
    i, j = np.array([(i, j) for j in range(7) for i in range(j)]).T
    p = np.array(list(permutations(range(7))))
    low, high = np.minimum(p[:, i], p[:, j]), np.maximum(p[:, i], p[:, j])
    action = 1 << (high * (high - 1) // 2 + low)
    index = {x: i for i, x in enumerate(reps)}
    partner = []
    for graph in reps:
        occupied = [e for e in range(21) if not (graph >> e) & 1]
        image = action[:, occupied].sum(axis=1)
        partner.append(index[int(image.min())])
    check(all(j != i and partner[j] == i for i, j in enumerate(partner)), "Bad complement")
    left = [i for i, j in enumerate(partner) if i < j]
    right = [partner[i] for i in left]
    check(len(left) == 522, "Unexpected pair count")
    return left, right


def recover(temp, binary, matrix):
    source = temp / "differences.txt"
    np.savetxt(source, matrix, fmt="%d", header="%d %d" % matrix.shape, comments="")
    out = subprocess.check_output([binary, source, "--kernel"], text=True).splitlines()
    check(out[-2] == "rank 521" and out[-1].startswith("kernel "), "Expected nullity one")
    vector = list(map(int, out[-1].split()[1:]))
    check(len(vector) == 522 and gcd(*vector) == 1, "Expected a primitive vector")
    # Python integers are necessary. Some weights have more than 100 digits.
    check(all(sum(int(c) * v for c, v in zip(row, vector) if c) == 0 for row in matrix),
          "Vector failed exact substitution")
    if next(x for x in vector if x) > 0:
        vector = [-x for x in vector]
    return vector


def rebuild():
    reps = read("law_reps")["7"]
    orbits(7, reps)
    left, right = pair_columns(reps)
    score = design_matrix(FIVE[:4], reps, verbose=False)
    diff = score[:, left] - score[:, right]
    # Edge counts e and 21-e give opposite rows. The first eleven suffice.
    edge = np.array([[int(reps[i].bit_count() == e) - int(reps[j].bit_count() == e)
                      for i, j in zip(left, right)] for e in range(11)], dtype=np.int64)
    zeros = np.array([[int(reps[i] == g or reps[j] == g) for i, j in zip(left, right)]
                      for g in ZERO], dtype=np.int64)
    check(zeros.sum(axis=1).tolist() == [1] * len(ZERO), "Bad zero coordinates")
    with TemporaryDirectory() as name:
        temp = Path(name)
        binary = temp / "rank"
        subprocess.run([os.getenv("CXX", "c++"), "-std=c++20", "-O3", HERE / "law_ranks.cpp",
                        "-lgmpxx", "-lgmp", "-o", binary], check=True)
        for matrix, expected in ((diff, 516), (np.vstack([diff, edge]), 517)):
            check(rational_rank(matrix, binary) == expected, "Unexpected rational rank")
        vector = recover(temp, binary, np.vstack([diff, edge, zeros]))
    print("Complement differences on 522 pairs have exact ranks 516, 517 and 521.", file=sys.stderr)
    data = sorted([reps[i if x > 0 else j], str(abs(x))]
                  for x, i, j in zip(vector, left, right) if x)
    check(len(data) == 307, "Unexpected number of positive weights")
    return "[\n" + ",\n".join("  " + json.dumps(row) for row in data) + "\n]\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--emit", action="store_true", help="print the JSON without reading the example")
    args = p.parse_args()
    if not __debug__:
        p.error("run without Python optimization")
    data = rebuild()
    if args.emit:
        sys.stdout.write(data)
    else:
        check(data == EXAMPLE.read_text(encoding="utf-8"), "Population differs from stored weights")
        print("Reconstructed all 307 integer weights and graph masks exactly.")


if __name__ == "__main__":
    main()
