"""Check seven-vertex designs for the open problem in Challenge.lean."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from four_pairs import answers
from law_check import orbits, read
from lawrank import pivots
import numpy as np

FOUR = ("337dfff", "37bcdff", "377cdff", "37dddff")
FIVE = ("37dddff", "337ddff", "337cdff", "357cfff", "347cdff")
PRIME = 1_000_003


def nested(word):
    """Either orientation of each inclusion is admissible."""
    for shift in (0, 2):
        roles = {(int(c, 16) >> shift) & 3 for c in word}
        if {1, 2} <= roles:
            return False
    return True


def decode(word):
    if not re.fullmatch("[0-9a-fA-F]{7}", word):
        raise argparse.ArgumentTypeError("use exactly seven hexadecimal digits per word")
    return word.lower()


def design_matrix(words, reps, verbose=True):
    blocks = []
    for word in words:
        block, allocations = answers(7, reps, word)
        if verbose:
            print(f"{word}   {allocations:4} allocations   {len(block):3} score pairs   "
                  + ("nested" if nested(word) else "unrestricted"), flush=True)
        blocks.append(block)
    # Entries are counts <= 5040. During elimination each product is below p².
    return np.vstack(blocks).astype(np.int64)


def rational_rank(matrix, binary=None):
    """GMP row elimination, independent of the modular rank test."""
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "rows.txt"
        np.savetxt(path, matrix, fmt="%d", header="%d %d" % matrix.shape, comments="")
        if binary is None:
            binary = Path(temp) / "rank"
            src = Path(__file__).resolve().with_name("law_ranks.cpp")
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", src,
                            "-lgmpxx", "-lgmp", "-o", binary], check=True)
        line = subprocess.check_output([binary, path], text=True).splitlines()[-1]
        match = re.fullmatch(r"rank (\d+)", line)
        if not match:
            raise ValueError(f"Unexpected rank output {line}")
        return int(match.group(1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("words", type=decode, nargs="*", metavar="WORD")
    parser.add_argument("--nested", action="store_true", help="require every question to be nested")
    parser.add_argument("--exact", action="store_true",
                        help="also compute rank over the rationals (requires C++20 and GMP)")
    parser.add_argument("--require-full", action="store_true",
                        help="return an error unless the checks certify full rank")
    opt = parser.parse_args()
    if not __debug__:
        parser.error("run without Python optimization so the checks are enabled")
    words = opt.words or (FIVE if opt.nested else FOUR)
    if len(words) > 8:
        parser.error("this small-design checker takes at most eight words")
    if opt.nested:
        for word in words:
            if not nested(word):
                parser.error(f"{word} has two incomparable sets within a question")
    reps = read("law_reps")["7"]
    orbits(7, reps)
    if len(reps) != 1044:
        raise ValueError("unexpected graph count")
    matrix = design_matrix(words, reps)
    rank = len(pivots(matrix, q=PRIME)[1])
    print(f"Rank modulo {PRIME:,} is {rank:,} of {len(reps):,}.")
    if opt.exact:
        exact = rational_rank(matrix)
        if not rank <= exact <= len(reps):
            raise ValueError("Inconsistent modular and exact ranks")
        print(f"Rank over the rationals is {exact:,} of {len(reps):,}.")
        if exact < len(reps):
            print(f"This design fails. Nullity over the rationals is {len(reps) - exact}.")
            if opt.require_full:
                sys.exit(1)
            return
        rank = exact
    if rank == len(reps):
        print("Full rank over the rationals is certified by a nonzero minor.")
    else:
        print("Inconclusive. A modular rank drop alone cannot prove a rational rank drop.")
        if opt.require_full:
            sys.exit(1)


if __name__ == "__main__":
    main()
