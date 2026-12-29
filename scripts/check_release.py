"""Quick consistency checks for a complete source distribution. Standard library only."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
from urllib.parse import unquote
from xml.etree import ElementTree

from design_page import page
from figure import picture
from formal import modules, TARGETS
from demo import analyze, GOOD, BAD, require

ROOT = Path(__file__).resolve().parents[1]
DIGESTS = ROOT / "verification/inputs.sha256"


def scientific_files():
    for item in ("Geometry.lean", "Challenge.lean", "lake-manifest.json", "lean-toolchain",
                 "lakefile.toml", "verification/targets.txt", "verification/Audit.lean",
                 "verification/nanoda.json", "demo.py", "explore.html", "design.html", "web/rank.js",
                 "web/design.template.html", "requirements.txt", "scripts/review.py", "docs/twins.svg",
                 "docs/Review.pdf"):
        yield ROOT / item
    for directory in ("Geometry", "checks", "papers"):
        for path in (ROOT / directory).rglob("*"):
            if path.is_file() and path.suffix in {
                ".lean", ".cpp", ".py", ".json", ".jsonl", ".txt", ".xz", ".g6", ".tex", ".sty",
                ".csv", ".sh", ".npz"
            }:
                yield path


def fingerprints():
    result = []
    for path in sorted(scientific_files()):
        require(path.is_file() and not path.is_symlink(), f"Missing source or symlink {path}")
        name = path.relative_to(ROOT).as_posix()
        result.append(f"{sha256(path.read_bytes()).hexdigest()}  {name}\n")
    return "".join(result)


def link_check(source, href):
    if href.startswith("https://"):
        return
    target, _, anchor = unquote(href).partition("#")
    path = (source.parent / target).resolve() if target else source
    require(path.is_relative_to(ROOT) and path.is_file(), f"Broken link {href} in {source.name}")
    if not anchor:
        return
    text = path.read_text(encoding="utf-8")
    line = re.fullmatch(r"L(\d+)(?:-L(\d+))?", anchor)
    if line:
        first, last = line.groups()
        require(1 <= int(first) <= int(last or first) <= len(text.splitlines()),
                f"Out-of-range line link {href}")
        return
    headings = re.findall(r"^#{1,6} +(.+)$", text, re.M)
    fragments = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}
    require(anchor in fragments, f"Missing heading {href} in {source.name}")


def links():
    count = 0
    for source in [ROOT / "README.md", ROOT / "CONTRIBUTING.md", ROOT / "checks/review/README.md",
                   *(ROOT / "docs").glob("*.md"), *(ROOT / "verification").glob("*.md")]:
        for ref in re.findall(r"\]\(([^)\n]+)\)", source.read_text(encoding="utf-8")):
            link_check(source, ref)
            count += 1
    return count


def lean():
    names = set(modules())
    require(len(names) == 143, "Expected 141 Geometry modules and two project roots")
    seen = set()
    pending = ["Challenge"]
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = ROOT / (mod.replace(".", "/") + ".lean")
        for dep in re.findall(r"^import (Geometry(?:\.\w+)*)$", path.read_text(), re.M):
            require(dep in names, f"Missing module {dep}")
            pending.append(dep)
    require(seen == names, f"Unreachable from Challenge: {names - seen}")
    targets = TARGETS.read_text().split()
    require(len(targets) == len(set(targets)) == 266, "Unexpected theorem inventory")
    index = (ROOT / "docs/THEOREMS.md").read_text()
    indexed = re.findall(r"^- \[.([^]\n]+).\]\(\.\./[^)]+\.lean#L", index, re.M)
    require(sorted(indexed) == sorted(targets), "Theorem links differ from inventory")
    require("Distinguishability.Seven.NestedFour" not in targets, "Open question in proof inventory")
    challenge = (ROOT / "Challenge.lean").read_text()
    require("def NestedFour : Prop" in challenge, "Missing open proposition")
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    require(all(re.fullmatch("[0-9a-f]{40}", p["rev"]) for p in lock["packages"]),
            "Unpinned dependency")


def cross_check():
    original = (ROOT / "docs/best-sets.svg").read_text(encoding="utf-8")
    ElementTree.fromstring(original)
    require(picture() == original, "Regenerate the diagram with python3 scripts/figure.py")
    require(page() == (ROOT / "design.html").read_text(encoding="utf-8"),
            "Regenerate design.html with python3 scripts/design_page.py")
    html = (ROOT / "explore.html").read_text(encoding="utf-8")
    arrays = [json.loads(s) for s in re.findall(r"adj:(\[.*?\]),xy:", html)]
    require(arrays == [list(map(list, g)) for g in (GOOD, BAD)], "The explorer graphs have changed")
    path = json.loads(re.search(r"const paths = (\[.+?\]);", html)[1])
    proof = (ROOT / "Geometry/DiamondResult.lean").read_text()
    require(",".join(map(str, path)) in proof, "The explorer's winning path differs from Lean")
    _, good, _ = analyze(GOOD)
    require(len(path) == 12, "Expected one prefix for each size")
    for k, mask in enumerate(path):
        vertices = frozenset(i for i in range(11) if mask >> i & 1)
        require(vertices in good[k], f"Suboptimal prefix at size {k}")
        require(k == 0 or path[k - 1] & mask == path[k - 1], "Broken inclusion")
    papers = {p.relative_to(ROOT).as_posix() for p in (ROOT / "papers").glob("*/*.tex")}
    index = (ROOT / "docs/PAPERS.md").read_text(encoding="utf-8")
    indexed = re.findall(r"^\| \[[^]]+\]\(\.\./(papers/[^)]+\.tex)\)", index, re.M)
    require(len(papers) == len(indexed) == 47 and set(indexed) == papers,
            "Manuscript inventory differs from docs/PAPERS.md")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--update-inputs", action="store_true",
                   help="regenerate the local source inventory after reviewed changes")
    opts = p.parse_args()
    lean()
    cross_check()
    digests = fingerprints()
    if opts.update_inputs:
        DIGESTS.write_text(digests, encoding="utf-8")
    n = links()
    require(DIGESTS.read_text(encoding="utf-8") == digests,
            "Research inputs differ. Review the changes before updating the inventory.")
    print(f"Checked {n} documentation links and {len(digests.splitlines())} research inputs.")
    print("The source tree, graphs, winner path and inventories agree. Run the proof and finite checks separately.")


if __name__ == "__main__":
    main()
