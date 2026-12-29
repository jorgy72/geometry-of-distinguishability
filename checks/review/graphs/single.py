"""How much can one extra single nested law add to either certified design?
Run verify_ranks.py first to check that the supplied bases span the two kernels.
"""

import itertools
import json
from math import gcd
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O")
cert = json.loads(Path(__file__).with_name("rank-certificate.json").read_text())
left, right = np.array(cert["pairs"]).T
edges = [(i, j) for j in range(7) for i in range(j)]
i, j = np.array(edges).T
bits = ((np.r_[left, right] >> np.arange(21)[:, None]) & 1).astype(np.int32)


def table(word):
    digits = np.array(
        sorted(set(itertools.permutations(list(map(int, word))))), dtype=np.int32
    )
    x, y = digits & 1, digits >> 1
    scores = (x[:, i] * y[:, j] + x[:, j] * y[:, i]) @ bits
    return np.array(
        [np.bincount(column, minlength=43) for column in scores.T], dtype=np.int64
    ).T


def rank(rows):
    """Integer elimination. Each projection has at most five columns."""
    pivots = {}
    for row in rows:
        assert all(type(t) is int for t in row)
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            p = pivots[j]
            row = [p[j] * x - row[j] * y for x, y in zip(row, p)]
            d = gcd(*row)
            if d:
                row = [x // d for x in row]
    return len(pivots)


tables = {
    "0" * (7 - m) + "1" * (m - n) + "3" * n: table(
        "0" * (7 - m) + "1" * (m - n) + "3" * n
    )
    for m in range(8)
    for n in range(m + 1)
}
assert len(tables) == 36
for idx, ex in enumerate(cert["examples"], 1):
    kernels = [
        np.array([row[1:] for row in ex[typ]], dtype=object).T
        for typ in ("odd", "even")
    ]

    def project(word):
        a, b = np.split(tables[word], 2, axis=1)
        return [
            ((a + s * b).astype(object) @ kernel).tolist()
            for s, kernel in zip((-1, 1), kernels)
        ]

    proj = {w: project(w) for w in tables}

    def gain(words):
        return sum(rank(row for w in words for row in proj[w][k]) for k in (0, 1))

    gains = {w: gain([w]) for w in proj}
    top = max(gains.values())
    best = sorted(w for w in gains if gains[w] == top)
    print("Design", idx, "best extra single", best, "gain", top, "rank", 1035 + top)
    print("All 36 single laws together, rank", 1035 + gain(proj))
    print(
        "Completes the best extra single", [w for w in proj if gain([best[0], w]) == 9]
    )
    assert (top, best) == [(2, ["0011133", "0011333"]), (8, ["0111333"])][idx - 1]
    assert gain(proj) == [3, 9][idx - 1]
    if idx == 2:
        assert gain(["0111333", "0011133"]) == 9
