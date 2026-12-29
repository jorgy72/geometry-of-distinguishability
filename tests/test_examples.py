"""Small independent tests for the graph and design tooling."""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "checks/code"))
sys.path.insert(0, str(ROOT / "checks"))
from collision import FULL, PAIRS, counts
from demo import GOOD, BAD, analyze
from design import FOUR, FIVE, decode, nested, design_matrix, rational_rank
from four_pairs import answers
from lawrank import pivots


def literal(k, mask, word):
    """Uncompressed, with multiplicity. Count both directions of every edge."""
    adj = [[0] * k for _ in range(k)]
    for j in range(k):
        for i in range(j):
            adj[i][j] = adj[j][i] = mask >> (j * (j - 1) // 2 + i) & 1
    table = Counter()
    for order in permutations(range(k)):
        sets = [[order[i] for i in range(k) if int(word[i], 16) >> bit & 1]
                for bit in range(4)]
        scores = [sum(adj[i][j] for i in sets[b] for j in sets[b + 1]) for b in (0, 2)]
        table[tuple(scores)] += 1
    return table


class Examples(unittest.TestCase):
    def test_demo(self):
        hist, a, yes = analyze(GOOD)
        other, b, no = analyze(BAD)
        self.assertEqual(hist, other)
        self.assertEqual((yes, no), (1728, 0))
        self.assertEqual(hist[4], {0: 2, 1: 52, 2: 127, 3: 112, 4: 35, 5: 2})
        self.assertFalse(a[4][0] & a[4][1])
        self.assertEqual(b[4][0] & b[4][1], {9})
        self.assertTrue(all(9 not in s for s in b[7]))

    def test_duplicate_edge(self):
        with self.assertRaisesRegex(ValueError, "repeated"):
            analyze(GOOD[:3] + ((0, 0),) + GOOD[4:])

    def test_word(self):
        self.assertEqual(decode("37CDffF"), "37cdfff")
        for word in ("", "ffff", "xyzaaaa", "12345678", "0012-33", "abcdefg"):
            with self.assertRaises(argparse.ArgumentTypeError):
                decode(word)
        self.assertEqual([nested(w) for w in FOUR], [True, False, True, True])
        self.assertTrue(all(map(nested, FIVE)))
        self.assertTrue(nested("0022aff"))
        self.assertFalse(nested("0000012"))
        self.assertFalse(nested("0000048"))

    def test_ticket_counts(self):
        self.assertEqual(PAIRS, FIVE)
        # A full set of labeled tickets has 7! permutations, including repeats.
        # In particular the integer weights must survive well past 53 bits.
        a = {1469: 10**101 + 1, 39585: 17}
        for word in ("fffffff", "37dddff", "347cdff"):
            left, right, total = counts(a, word)
            repeats = 5040 * sum(a.values()) // total
            for flip, compressed in ((0, left), (FULL, right)):
                expected = Counter()
                for graph, w in a.items():
                    for pair, n in literal(7, graph ^ flip, word).items():
                        expected[pair] += n * w
                self.assertEqual({p: n * repeats for p, n in compressed.items()}, expected)

    def test_allocations_and_overlap(self):
        k = 4
        reps = [0, 1, 3, 7, 11, 13, 31, 63]
        for word in ("0000", "ffff", "37bc", "337d", "345f", "4812"):
            counts = [literal(k, mask, word) for mask in reps]
            keys = sorted(set().union(*counts))
            expected = np.array([[c[key] for c in counts] for key in keys])
            data, allocations = answers(k, reps, word)
            self.assertTrue((data.sum(axis=0) == allocations).all())
            np.testing.assert_array_equal(data * 24, expected * allocations)
        self.assertEqual(literal(4, 63, "ffff"), {(12, 12): 24})

    def test_invariances(self):
        reps = [0, 1, 2, 7, 128, 510, 12345, 2**21 - 1]
        a = design_matrix([FOUR[1]], reps, verbose=False)
        b = design_matrix([FOUR[1][::-1]], reps, verbose=False)
        np.testing.assert_array_equal(a, b)

    def test_bad_prime_is_inconclusive(self):
        matrix = np.array([[1, 0], [2, 3]], dtype=np.int64)
        self.assertEqual(len(pivots(matrix, q=3)[0]), 1)
        self.assertEqual(len(pivots(matrix, q=5)[0]), 2)
        self.assertEqual(rational_rank(matrix), 2)


if __name__ == "__main__":
    unittest.main()
