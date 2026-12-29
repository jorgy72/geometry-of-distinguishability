"""Verify a collision of four joint laws by counting tickets, with no dependencies.

A is a weighted population of seven-vertex graphs. B is obtained by complementing
each graph in A and retaining its weight. Each draw is relabeled uniformly.
Run with extra seven-hex-digit words to check whether they separate A and B.
"""
import argparse
from collections import Counter
from itertools import combinations, permutations
import json
from math import factorial, gcd, prod
from pathlib import Path
import re

V = tuple(range(7))
EDGES = tuple((i, j) for j in V for i in range(j))
FULL = (1 << len(EDGES)) - 1
PAIRS = ("37dddff", "337ddff", "337cdff", "357cfff", "347cdff")
DATA = Path(__file__).resolve().parent / "examples/complement.json"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def bit(i, j):
    i, j = sorted((i, j))
    return 1 << (j * (j - 1) // 2 + i)


def read_population(path=DATA):
    entries = json.loads(path.read_text(encoding="utf-8"))
    check(len(entries) == 307, "Wrong number of graph types")
    a = {}
    for graph, digits in entries:
        check(type(graph) is int and 0 <= graph <= FULL, "Invalid graph mask")
        check(graph not in a and isinstance(digits, str) and re.fullmatch("[1-9][0-9]*", digits),
              "Bad weight or duplicate")
        a[graph] = int(digits)
    check(gcd(*a.values()) == 1, "Weights are not primitive")
    return a


def check_disjoint(a):
    # Minimum image of the complement is FULL minus the maximum image.
    # This needs no precomputed graph catalog or isomorphism package.
    actions = [tuple(bit(p[i], p[j]) for i, j in EDGES) for p in permutations(V)]
    b = set()
    for graph in a:
        edges = [e for e in range(21) if graph >> e & 1]
        images = [sum(action[e] for e in edges) for action in actions]
        check(min(images) == graph, "Noncanonical graph mask")
        b.add(FULL - max(images))
    check(len(b) == len(a) and b.isdisjoint(a), "The two supports must be disjoint")


def masses(a, f):
    left, right = Counter(), Counter()
    for graph, weight in a.items():
        left[f(graph)] += weight
        right[f(FULL ^ graph)] += weight
    return left, right


def masks(roles, shift):
    # One mask for each direction of P × Q. An edge inside both sets contributes twice.
    p, q = 1 << shift, 2 << shift
    return tuple(sum(bit(i, j) for i, j in order if roles[i] & p and roles[j] & q)
                 for order in (EDGES, ((j, i) for i, j in EDGES)))


def counts(a, word):
    check(re.fullmatch("[0-9a-fA-F]{7}", word), "Use seven hexadecimal digits per word")
    roles = tuple(int(ch, 16) for ch in word)
    plans = set(permutations(roles))
    repeats = prod(factorial(n) for n in Counter(roles).values())
    check(len(plans) * repeats == factorial(7), "Wrong assignment count")
    left, right = Counter(), Counter()
    for v in plans:
        u, w = masks(v, 0)
        x, y = masks(v, 2)
        for graph, weight in a.items():
            for g, out in ((graph, left), (FULL ^ graph, right)):
                r = (u & g).bit_count() + (w & g).bit_count()
                s = (x & g).bit_count() + (y & g).bit_count()
                out[r, s] += weight
    total = sum(a.values()) * len(plans)
    check(sum(left.values()) == sum(right.values()) == total, "Histogram lost mass")
    return left, right, total


def compare(a, word):
    left, right, total = counts(a, word)
    delta = {k: left[k] - right[k] for k in left.keys() | right.keys() if left[k] != right[k]}
    if not delta:
        print(f"{word}  identical laws, {len(left)} possible answers in each")
        return True
    k = max(sorted(delta), key=lambda key: abs(delta[key]))
    variation = sum(d for d in delta.values() if d > 0) / total
    print(f"{word}  {len(delta)} probabilities differ, total variation ≈ {variation:.9g}")
    print(f"         largest gap at {k},  A ≈ {left[k]/total:.9g}  B ≈ {right[k]/total:.9g}")
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="*", metavar="WORD", help="an extra pair in hexadecimal")
    args = parser.parse_args()
    if not all(re.fullmatch("[0-9a-fA-F]{7}", word) for word in args.words):
        parser.error("use seven hexadecimal digits per word")
    a = read_population()
    check_disjoint(a)
    total = sum(a.values())
    print(f"Disjoint populations of {len(a)} types each. Each total weight has {len(str(total))} digits.")
    h, k = masses(a, int.bit_count)
    check(h == k, "Edge counts differ")
    print(f"Same edge-count distribution on {sorted(h)}.")
    triangles = [bit(i, j) | bit(i, k) | bit(j, k) for i, j, k in combinations(V, 3)]
    p, q = masses(a, lambda g: sum((g & t) == t for t in triangles))
    check(p[0] != q[0], "Triangle-free probabilities must differ")
    print(f"Triangle-free probabilities  A ≈ {p[0]/total:.9g}  B ≈ {q[0]/total:.9g}")
    for i, word in enumerate(PAIRS):
        check(compare(a, word) == (i < 4), f"Unexpected result for {word}")
    if args.words:
        print("Additional words")
        for word in args.words:
            compare(a, word)


if __name__ == "__main__":
    main()
