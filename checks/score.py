"""Replay the 20-question construction, the full trie and upper recurrences."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

CODE = Path(__file__).resolve().parent / "strategy"


def step(*args, **options):
    print("+", *(Path(x).name if isinstance(x, Path) else x for x in args), flush=True)
    subprocess.run(args, check=True, **options)


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Assertions are required. Remove -O and PYTHONOPTIMIZE.")
    if sys.byteorder != "little":
        raise RuntimeError("The two C++ readers require a little-endian host.")
    python = [sys.executable, "-B"]
    with tempfile.TemporaryDirectory() as d:
        dest = Path(d)
        gates = dest / "gates.bin"
        step(*python, CODE / "million.py", "--full", "--export", gates)
        if gates.stat().st_size != 586115 * 70:
            raise ValueError("Incorrect size for the gate catalogue")
        for name in ("corner", "pairlast", "endgame", "certify", "slope", "last"):
            step(*python, CODE / (name + ".py"))
        for name in ("million_check", "replay", "bounds"):
            exe = dest / name
            step(os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                 CODE / (name + ".cpp"), "-o", exe)
            if name == "bounds":
                step(exe)
            else:
                with gates.open("rb") as src:
                    step(exe, stdin=src)
    print("All score checks passed. Read papers/I/Score.tex for the relaxation argument.")


if __name__ == "__main__":
    main()
