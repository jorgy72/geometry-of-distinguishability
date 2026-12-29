"""Exact counterexample for the FIRST proposed four-word design. Standard library only."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial

if not __debug__:
    raise ValueError("Run with assertions on")
V = range(7)
A = (104108, 106280)
B = (102188, 106208)
words = ("17ccfff", "337ddff", "377cdff", "37dddff")
perms = list(permutations(V))


def edges(m):
    return [(i, j) for j in V for i in range(j) if (m >> (j * (j - 1) // 2 + i)) & 1]


def encode(x, y):
    a, b = sorted((x, y))
    return 1 << (b * (b - 1) // 2 + a)


def action(es, p):
    return sum(encode(p[i], p[j]) for i, j in es)


def joint(m, word):
    assert len(word) == 7 and set(word) <= set("013457cdf")
    d = [int(c, 16) for c in word]
    e = edges(m)

    def table(k):
        p = [x >> k & 1 for x in d]
        q = [x >> (k + 1) & 1 for x in d]
        return [[p[i] * q[j] + p[j] * q[i] for j in V] for i in V]

    s, t = table(0), table(2)
    return Counter(
        (sum(s[p[i]][p[j]] for i, j in e), sum(t[p[i]][p[j]] for i, j in e))
        for p in perms
    )


def test(w):
    ha, hb, hc, hd = [joint(m, w) for m in A + B]
    x, y = ha + hb, hc + hd
    assert sum(x.values()) == sum(y.values()) == 2 * factorial(7)
    dif = {k: x[k] - y[k] for k in set(x) | set(y) if x[k] != y[k]}
    tv = Fraction(sum(map(abs, dif.values())), 4 * factorial(7))
    print(w, "outcomes", len(set(x) | set(y)), "unequal", len(dif), "TV", tv)
    if dif:
        k = min(dif, key=lambda u: (-abs(dif[u]), u))
        print("  largest gap at", k, "counts", x[k], y[k])
    return x == y


if __name__ == "__main__":
    assert len(set(A + B)) == 4
    for m in A + B:
        es = edges(m)
        assert len(es) == 9 and min(action(es, p) for p in perms) == m
        print(m, es)
    for w in words:
        assert test(w)
    # A degree-two twin pair is two vertices with identical two-element neighbourhoods.
    for m in A + B:
        es = edges(m)
        adj = [{j for j in V if tuple(sorted((i, j))) in es} for i in V]
        assert sorted(map(len, adj)) == [2, 2, 2, 3, 3, 3, 3]
        twins = [
            (i, j)
            for i, j in combinations(V, 2)
            if adj[i] == adj[j] and len(adj[i]) == 2
        ]
        assert twins == ([(5, 6)] if m == 102188 else [])
        print(m, "degree-two twin pairs", twins)
    x, y = [sum(joint(m, "0011133")[(0, 0)] for m in group) for group in [A, B]]
    assert (x, y) == (0, 24)
    print(
        "Single nested question 0011133. Probability of zero:",
        Fraction(x, 10080),
        Fraction(y, 10080),
    )
    # Compare every possible size of a single nested question.
    found = []
    for m in range(8):
        for n in range(m + 1):
            w = "0" * (7 - m) + "1" * (m - n) + "3" * n
            if sum((joint(g, w) for g in A), Counter()) != sum(
                (joint(g, w) for g in B), Counter()
            ):
                found.append(w)
    assert sorted(found) == ["0011133", "0011333"]
    print(
        "Separating nested single questions, up to relabeling and inclusion orientation:",
        found,
    )
