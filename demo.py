"""Two graphs, one histogram, incompatible answers. Python 3.10+, no packages.

Run `python3 demo.py` from a clone. The independent calculation below uses
sets and edge lists. Geometry/Diamonds.lean uses bit masks and a bijection.
"""
from collections import Counter
from itertools import combinations
from math import comb

# Entry j lists the neighbors of j with smaller labels. See Eleven, page 2.
GOOD = ((), (), (), (0,), (1,), (0, 2), (0, 1, 2), (2, 3, 4),
        (1, 2, 3, 6), (0, 1, 4, 5), (3, 4, 5, 7))
BAD = ((), (), (), (), (0, 1), (2, 3), (0, 1, 2), (0, 2, 3),
       (0, 3, 5, 6), (1, 3, 4, 5), (1, 2, 4, 7))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def analyze(earlier):
    """Return the full histogram, all best sets, and count of best orders."""
    vertices = range(len(earlier))
    edges = [(i, j) for j, neighbors in enumerate(earlier) for i in neighbors]
    require(all(0 <= i < j for i, j in edges), "bad endpoint")
    require(len(set(edges)) == len(edges), "repeated edge")
    degree = Counter(v for edge in edges for v in edge)
    require(all(degree[i] == 4 for i in vertices), "expected a 4-regular graph")

    hist, best_sets = [], []
    paths = {frozenset(): 1}
    for k in range(len(earlier) + 1):
        scores = {}
        for subset in combinations(vertices, k):
            s = frozenset(subset)
            scores[s] = sum(i in s and j in s for i, j in edges)
        hist.append(Counter(scores.values()))
        require(sum(hist[k].values()) == comb(len(earlier), k), "missing subset")
        best = max(hist[k])
        best_sets.append([s for s, score in scores.items() if score == best])
        if k:
            # An order ending at S extends an optimal order on S minus its last vertex.
            for s in best_sets[k]:
                paths[s] = sum(paths.get(s - {v}, 0) for v in s)
    return hist, best_sets, paths.get(frozenset(vertices), 0)


def main():
    a, good, yes = analyze(GOOD)
    b, bad, no = analyze(BAD)
    require(a == b, "histograms differ")
    require((yes, no) == (1728, 0), "unexpected order counts")
    require(all(9 in s for s in bad[4]), "a best four-set omits vertex 9")
    require(all(9 not in s for s in bad[7]), "a best seven-set contains vertex 9")
    print("All 2,048 subsets per graph checked. Every histogram matches.")
    print("Size          ", *range(12))
    print("Maximum edges ", *(max(row) for row in a))
    for name, sets, count in [("A", good, yes), ("B", bad, no)]:
        print(f"Graph {name} has {count:,} optimal orders.")
        print("  Best four-sets", [sorted(s) for s in sets[4]])
    print("In B, every best four-set contains 9. Every best seven-set omits 9.")


if __name__ == "__main__":
    main()
