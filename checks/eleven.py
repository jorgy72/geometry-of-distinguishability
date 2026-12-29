"""Replay the two graphs, census, hidden-label experiment and trace calculations."""
from fractions import Fraction
import json
import os
from pathlib import Path
from subprocess import PIPE
import sys
import tempfile

from replay import CODE, EVIDENCE, compile_program, py


def compare(name, *args):
    raw = py(name, *args, stdout=PIPE, text=True).stdout
    expected = (EVIDENCE / f"{name}.jsonl").read_text()
    if [json.loads(x) for x in raw.splitlines()] != [json.loads(x) for x in expected.splitlines()]:
        raise ValueError(f"{name} differs from the archived results")


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Assertions are required. Remove -O and PYTHONOPTIMIZE.")
    sys.path.insert(0, str(CODE))
    from graphs import best_chains, charpoly, dia, family
    from ising import base

    graphs = base()
    edges = [graphs[side]["E"] for side in ("yes", "no")]
    assert all(dia(11, e) == 3 for e in edges)
    assert charpoly(11, edges[0]) == charpoly(11, edges[1])
    a, b = [family(11, e) for e in edges]
    assert a[1:3] == b[1:3]
    assert [best_chains(u[3])[0] for u in [a, b]] == [1728, 0]
    assert [best_chains(u[3][4:8])[0] for u in [a, b]] == [12, 0]
    print("Adjacency polynomials agree. Optimal order counts are 1728 and 0.")

    py("diamond_table")
    py("verify_graphs")
    result = json.loads(py("hidden_graph", stdout=PIPE).stdout)
    assert Fraction(result["balanced_accuracy"]) == Fraction(1171, 2310)
    assert Fraction(result["fixed_top"][0][0]) == Fraction(16, 1155)
    assert ["16/1155", 5, 3, 0] in result["fixed_top"]
    print("Best fixed and adaptive success with two queries is 1171/2310.")
    compare("ising")
    with tempfile.TemporaryDirectory() as tmp:
        compare("moments", compile_program(Path(tmp), "ising_matrix"))
    print("Trace differences through power 16 agree with all three coefficient rows.")


if __name__ == "__main__":
    main()
