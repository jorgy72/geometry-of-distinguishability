"""Stand-alone verification of both four-pair examples. Requires Python 3 and NumPy."""

import itertools
import json
from pathlib import Path

import numpy as np

if not __debug__:
    raise ValueError("Run without -O")
data = json.loads(Path(__file__).with_name("rank-certificate.json").read_text())
L, R = np.array(data["pairs"], dtype=np.int64).T
rep = np.r_[L, R]
assert len(L) == len(R) == 522 and len(set(rep)) == 1044
assert min(rep) >= 0 and max(rep) < 2**21
i, j = np.array([(i, j) for j in range(7) for i in range(j)]).T
pi = np.array(list(itertools.permutations(range(7))), dtype=np.int64)
a, b = np.minimum(pi[:, i], pi[:, j]), np.maximum(pi[:, i], pi[:, j])
action = 1 << (b * (b - 1) // 2 + a)
size = 0
for g, partner in zip(rep, np.r_[R, L]):
    images = action[:, [bool(g >> k & 1) for k in range(21)]].sum(axis=1)
    assert g == images.min() and partner == 2**21 - 1 - images.max()
    size += len(np.unique(images))
assert size == 2**21
print("Checked all graph types, their orbits and their complements.")


def block(word):
    assert len(word) == 7 and set(word) <= set("013457cdf")
    # All 7! simultaneous relabelings, including repetitions. Each histogram
    # block may be scaled by the same nonzero multiplicity for every column.
    z = np.array([int(c, 16) for c in word])[pi]

    def score(s):
        p = z >> s & 1
        q = z >> (s + 1) & 1
        return p[:, i] * q[:, j] + q[:, i] * p[:, j]

    # Scores are at most 42. Pack them as digits in base 64.
    scores = (score(0) * 64 + score(2)).astype(np.int32) @ (
        (rep >> np.arange(21)[:, None]) & 1
    ).astype(np.int32)
    counts = np.array(
        [np.bincount(s, minlength=4096) for s in scores.T], dtype=np.int64
    ).T
    assert (counts.sum(axis=0) == 5040).all()
    return counts[counts.any(axis=1)]


def lower(B, p=65521):
    assert p * p < 2**62 and all(p % v for v in range(2, 257))
    C = B % p
    r = 0
    for k in range(C.shape[1]):
        nz = np.flatnonzero(C[r:, k])
        if not len(nz):
            continue
        t = r + int(nz[0])
        C[[r, t]] = C[[t, r]]
        C[r, k:] = C[r, k:] * pow(int(C[r, k]), -1, p) % p
        v = np.flatnonzero(C[r + 1 :, k]) + r + 1
        if len(v):
            C[v, k:] = (C[v, k:] - C[v, k, None] * C[r, k:]) % p
        r += 1
    return r


def verify(B, certificate):
    # The specified coordinates give a nonsingular diagonal minor of the
    # kernel vectors, proving their independence. No floating-point tests.
    for k, vec in enumerate(certificate):
        p, x = vec[0], vec[1:]
        assert len(x) == 522 and 0 <= p < 522 and x[p]
        assert all(i == k or x[v[0]] == 0 for i, v in enumerate(certificate))
    K = np.array([v[1:] for v in certificate], dtype=object).T
    assert all(type(n) is int for n in K.flat)
    for row in B:
        idx = np.flatnonzero(row)
        if len(idx):
            assert all(x == 0 for x in row[idx].astype(object) @ K[idx, :])
    d = lower(B)
    assert d + len(certificate) == B.shape[1]
    return d


expected = [
    ["17ccfff", "337ddff", "377cdff", "37dddff"],
    ["337cdff", "337dfff", "377cdff", "377ddff"],
]
assert [c["words"] for c in data["examples"]] == expected
for example in data["examples"]:
    M = np.vstack([block(word) for word in example["words"]])
    A, B = M[:, :522], M[:, 522:]
    # Row reversal of both scores corresponds to column complementation.
    # Even and odd images are therefore disjoint over the rationals.
    e = verify(A + B, example["even"])
    o = verify(A - B, example["odd"])
    assert (o, e) == (517, 518)
    print(
        " ".join(example["words"]),
        "odd",
        o,
        "even",
        e,
        "rank",
        e + o,
        "nullity",
        1044 - e - o,
        flush=True,
    )
