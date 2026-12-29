"""Checks for the graph and transfer follow-up. The two long searches are opt-in."""

from collections import Counter
import csv
import json
from pathlib import Path
import subprocess
import sys
import unittest

import numpy as np

HERE = Path(__file__).resolve().parents[1] / "checks" / "review"
sys.path.insert(0, str(HERE / "transfer"))
from cases import cases, streams


class Review(unittest.TestCase):
    def check_script(self, name):
        return subprocess.check_output([sys.executable, HERE / name], text=True)

    def test_twins(self):
        output = self.check_script("graphs/collision.py")
        self.assertIn("Probability of zero: 0 1/420", output)
        self.assertEqual(output.count("unequal 0 TV 0"), 4)

    def test_two_exact_ranks(self):
        output = self.check_script("graphs/verify_ranks.py")
        self.assertEqual(output.count("odd 517 even 518 rank 1035 nullity 9"), 2)
        self.check_script("graphs/single.py")

    def test_frozen_example(self):
        result = self.check_script("case/verify_case.py")
        self.assertEqual(result, (HERE / "case/case-results.txt").read_text())

    def test_weights_and_inputs(self):
        # Cross-link the standard library witness to the independent cohort checker.
        sample = json.loads((HERE / "case/case.json").read_text())
        self.assertEqual(
            (sample["seed"], sample["tag"], sample["bank"], sample["index"]),
            (31122616, -1, 1, 58),
        )
        self.assertEqual(sample["changingSeed"], streams[31122600][0])
        shapes = {"w": (32, 32), "e": (4, 32), "b": (32,), "o": (32, 2), "r": (2,)}
        for base in streams:
            for part, start, stop in [("rest", 16, 96), ("group", 0, 16)]:
                weight = HERE / "transfer/weights" / f"{part}-{base}.npz"
                with np.load(weight, allow_pickle=False) as archive:
                    expected = {
                        f"s{base + i}_{k}": shape
                        for i in range(start, stop)
                        for k, shape in shapes.items()
                    }
                    self.assertCountEqual(archive.files, expected.keys())
                    for name, shape in expected.items():
                        arr = archive[name]
                        self.assertEqual(arr.shape, shape)
                        self.assertEqual(arr.dtype, np.float64)
                        self.assertTrue(np.isfinite(arr).all())
                        if name.startswith("s31122616_"):
                            values = sample["weights"][name[-1]]
                            a = np.vectorize(float.fromhex, otypes=[float])(values)
                            self.assertEqual(a.tobytes(), arr.tobytes())
            seen = set()
            for split in [0, 1]:
                inputs = {(b, i): x for b, i, x in cases(base, split)}
                self.assertEqual(len(inputs), 640)
                self.assertEqual(
                    Counter(b for b, i in inputs), {0: 128, 1: 256, 2: 256}
                )
                for (b, i), x in inputs.items():
                    self.assertTrue(np.array_equal(x, inputs[b, i ^ 128]))
                selected = {i for b, i in inputs if b == 0}
                self.assertFalse(selected & seen)
                seen.update(selected)
                if base == 31122600 and split == 0:
                    history = inputs[1, 58]
                    self.assertTrue(np.array_equal(history[:, 0], history[:, 1]))
                    self.assertEqual(
                        "".join("+" if x > 0 else "-" for x in history[:, 0]),
                        sample["agreement"],
                    )
            self.assertEqual(len(seen), 256)

    def test_detection_ledger(self):
        with (HERE / "transfer/opportunities.csv").open() as f:
            rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]
        self.assertEqual(len(rows), 173)
        self.assertEqual(
            len({(r["seed"], r["split"], r["bank"], r["index"]) for r in rows}), 173
        )
        self.assertEqual(len({r["seed"] for r in rows}), 47)
        self.assertEqual(Counter(r["cost"] for r in rows), {2: 163, 1: 10})
        keys = "miss2 miss9 miss9even miss12 miss15 miss15even miss174".split()
        for r in rows:
            self.assertTrue(all(r[k] in [0, 1] for k in keys))
        for s, t in enumerate(
            [[90, 41, 44, 22, 25, 27, 2], [83, 33, 34, 17, 21, 20, 0]]
        ):
            self.assertEqual(
                [sum(r[k] for r in rows if r["split"] == s) for k in keys], t
            )
        self.assertEqual(sum(r["miss15"] * r["miss15even"] for r in rows), 16)
        self.assertEqual(len({r["seed"] for r in rows if r["miss15"]}), 14)
        rest = [r for r in rows if r["seed"] != 31122692]
        self.assertEqual(
            (len(rest), sum(r["miss12"] for r in rest), sum(r["miss15"] for r in rest)),
            (146, 30, 24),
        )
        self.assertEqual(
            {
                (r["seed"], r["split"], r["bank"], r["index"])
                for r in rows
                if r["miss174"]
            },
            {(31122616, 0, 1, 58), (31122692, 0, 0, 133)},
        )


if __name__ == "__main__":
    unittest.main()
