"""Replay the small graph results. Run without -O. All writes go to scratch."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CODE = ROOT / "code"
EVIDENCE = ROOT / "evidence"


def run(*args, **options):
    print("+", *(Path(x).name if isinstance(x, Path) else x for x in args), flush=True)
    return subprocess.run(args, check=True, **options)


def py(name, *args, **options):
    return run(sys.executable, "-B", CODE / (name + ".py"), *args, **options)


def compile_program(where, name, gmp=False):
    target = where / name
    run(os.environ.get("CXX", "c++"), "-std=c++20", "-O3", CODE / (name + ".cpp"),
        *(["-lgmpxx", "-lgmp"] if gmp else []), "-o", target)
    return target


def full(where):
    rank = compile_program(where, "law_ranks", gmp=True)
    panel = compile_program(where, "panel_laws")
    second = compile_program(where, "two_rank")
    reps = json.loads((EVIDENCE / "law_reps.json").read_text())
    with (where / "tables").open("w+b") as data:
        run(panel, *map(str, range(1, 8)), stdout=data)
        data.seek(0)
        py("law_check", "--raw", "--dump", where, stdin=data)

    # Independent exact ranks, followed by minimum ticket checks.
    expected = [(1, 1, 1), (2, 2, 2), (4, 4, 4), (9, 11, 11),
                (17, 33, 34), (30, 92, 129), (48, 197, 336)]
    for n, row in enumerate(expected, 1):
        for i, r in enumerate(row):
            file = where / f"mat{n}{i}.txt"
            out = run(rank, file, text=True, capture_output=True).stdout
            if out.splitlines()[-1] != f"rank {r}":
                raise ValueError(f"Rational rank mismatch for {file.name}")
    for level, tickets in enumerate([2, 4, 5]):
        run(rank, where / f"mat{4 + level}{level}.txt", str(tickets - 1))
    for level, tickets in enumerate([2, 6, 3]):
        n = 5 + level
        buckets = where / f"b{n}"
        buckets.write_text(" ".join(str(x.bit_count()) for x in reps[str(n)]))
        run(rank, where / f"mat{n}{level}.txt", str(tickets - 1), buckets)

    # Recount the two successful designs using an independent prime and scoring rule.
    for name, alphabet, words, ranks in [
        ("four_pairs", "0123456789abcdef", "337dfff 37bcdff 377cdff 37dddff", [381, 671, 883, 1044]),
        ("five_pairs", "013457cdf", "37dddff 337ddff 337cdff 357cfff 347cdff", [374, 651, 867, 1034, 1044]),
    ]:
        answers = run(second, "7", alphabet, "read", *words.split(), text=True,
                      input=" ".join(map(str, reps["7"])), capture_output=True).stdout
        print(answers, end="", flush=True)
        if [int(line.split()[1]) for line in answers.splitlines()[:-1]] != ranks:
            raise ValueError("Unexpected rank in the independent replay")
        py(name)
    py("three_full", rank)
    # Dropping the last of the five nested pairs really loses ten dimensions.
    # A modular calculation alone would only certify the lower bound.
    sys.path.insert(0, str(CODE))
    from design import FIVE, design_matrix, rational_rank
    matrix = design_matrix(FIVE[:4], reps["7"], verbose=False)
    if matrix.shape != (1555, 1044) or rational_rank(matrix, rank) != 1034:
        raise ValueError("Unexpected rank for the four-pair prefix")
    print("First four nested pairs have exact rank 1034 and nullity 10.")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--full", action="store_true",
                      help="include the C++/GMP replay and three-pair impossibility")
    options = args.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Assertions are required. Remove -O and PYTHONOPTIMIZE.")
    if options.full:
        with tempfile.TemporaryDirectory() as tmp:
            full(Path(tmp))
    else:
        py("law_check")
        py("design", "--require-full")
        py("design", "--nested", "--require-full")
    for name in ("two_small", "mixed_two", "six_exact"):
        py(name)
    print("Requested graph checks passed.")


if __name__ == "__main__":
    main()
