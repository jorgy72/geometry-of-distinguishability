"""Rebuild design.html from its source files and the checked graph masks."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def page():
    masks = json.loads((ROOT / "checks/evidence/law_reps.json").read_text())["7"]
    sample = json.loads((ROOT / "checks/examples/complement.json").read_text(encoding="utf-8"))
    if len(sample) != 307 or not all(type(g) is int and g in masks and
                                     type(w) is str and w.isascii() and w.isdecimal() and int(w) > 0
                                     for g, w in sample):
        raise ValueError("Expected a graph population with positive integer weights")
    template = (ROOT / "web/design.template.html").read_text(encoding="utf-8")
    code = (ROOT / "web/rank.js").read_text(encoding="utf-8")
    if "</script" in code.lower() or len(masks) != 1044:
        raise ValueError("Unsafe script embedding or unexpected graph inventory")
    if not all(type(m) is int and 0 <= m < 2**21 for m in masks):
        raise ValueError("Expected 21-bit integer masks")
    return template.replace("__RANK_JS__", code.rstrip()).replace(
        "__GRAPH_MASKS__", json.dumps(masks, separators=(",", ":"))
    ).replace("__EXAMPLE_WEIGHTS__", json.dumps(sample, separators=(",", ":")))


if __name__ == "__main__":
    (ROOT / "design.html").write_text(page(), encoding="utf-8")
