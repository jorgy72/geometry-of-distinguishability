"""Replay the 9- and 10-vertex examples and, optionally, the smaller-size exclusions."""
import argparse
from fractions import Fraction
import json
import lzma
import os
from pathlib import Path
from subprocess import PIPE
import tempfile

from replay import EVIDENCE, compile_program, py, run


def load_witness(name):
    with lzma.open(EVIDENCE / f"{name}.json.xz", "rt") as file:
        return json.load(file)


def witnesses(tmp):
    checker = compile_program(tmp, "check_extreme", gmp=True)
    for k, name, total, yes, lo, hi in [
        (9, "nine_extreme", 964, 454, 8, 24),
        (10, "ten_joint", 777, 382, 24, 24),
    ]:
        data = load_witness(name)
        assert len(data) == total
        assert all(type(g) is int and type(w) is int and w != 0 for g, w in data)
        assert len({g for g, w in data}) == total
        assert sum(w for g, w in data) == 0 and sum(w < 0 for g, w in data) == yes
        sizes = [g.bit_count() for g, w in data]
        assert (min(sizes), max(sizes)) == (lo, hi)
        raw = "".join(f"{g} {w}\n" for g, w in data).encode()
        run(checker, str(k), input=raw)

    # Here raw is the 10-vertex witness. Check additional observations and controls.
    py("deck_verify", "10", EVIDENCE / "ten_joint.json.xz", "pdj56!")
    second = compile_program(tmp, "two_induced", gmp=True)
    with (tmp / "joint").open("w+b") as file:
        run(second, "10", input=raw, stdout=file)
        file.seek(0)
        output = py("two_bayes", "10", stdin=file, stdout=PIPE)
    result = json.loads(output.stdout)
    assert result == load_witness("twojoint")
    budgets = result["direct"]["union"]
    for mode in ("fixed", "adaptive"):
        assert all(Fraction(x[mode]) == Fraction(1, 2) for x in budgets[:7])
        assert Fraction(budgets[7][mode]) > Fraction(1, 2)
    assert budgets[7]["fixed_design"] == [3, 4, 0]
    assert Fraction(budgets[10]["adaptive"]) > Fraction(budgets[10]["fixed"])


def exclusions(tmp):
    enum = compile_program(tmp, "wide_laws")
    with (tmp / "eight").open("w+b") as file:
        run(enum, "8", stdout=file)
        file.seek(0)
        py("eight_check", "--second", stdin=file)

    nine = compile_program(tmp, "nine_check")
    with (tmp / "nine").open("w+b") as file:
        py("nine_coeff", stdout=file)
        run(enum, "--classes", "9", stdout=file)
        file.seek(0)
        run(nine, stdin=file)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="include all eight-vertex graphs and nine-vertex edge strata")
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Assertions are required. Remove -O and PYTHONOPTIMIZE.")
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        witnesses(tmp)
        if args.full:
            exclusions(tmp)
    print("Requested extreme examples and checks passed.")


if __name__ == "__main__":
    main()
