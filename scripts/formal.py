"""Build, check and index the named Lean theorems, with optional external replay."""
import argparse
from collections import defaultdict
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from exportscan import inspect

ROOT = Path(__file__).resolve().parents[1]
TARGETS = ROOT / "verification/targets.txt"
DOC = ROOT / "docs/THEOREMS.md"
TOPICS = {
    "Distinguishability": "What a histogram cannot decide",
    "Diamonds": "Two graphs on eleven vertices",
    "Twenty": "Exact identification costs",
    "Timing": "Sequential choices and losses",
    "Prices": "Lower bounds on the price of matching",
    "Twin": "Signed constructions",
    "Simple": "Families of binary experiments",
    "Robust": "Adaptive and fixed tests with ambiguity",
    "Incomplete": "Incomplete observations",
    "Marked": "Recoloring and marked trajectories",
    "SumDial": "Representations, growth and delayed changes",
    "Dials": "Contraction, clocks and settings",
    "Duplex": "Encoding and decoding using recurrent histories",
    "Mirror": "Calibration and interleaving",
    "Coedit": "Two edits and paired menus",
}


def run(*args, **opts):
    try:
        return subprocess.run(args, cwd=ROOT, check=True, **opts)
    except subprocess.CalledProcessError as error:
        for data in (error.stdout, error.stderr):
            if data:
                print(data, flush=True)
        raise


def index(output):
    groups = defaultdict(list)
    seen = []
    for line in output.splitlines():
        if not line.startswith("TARGET "):
            continue
        _, name, mod, start, end = line.split()
        source = mod.replace(".", "/") + ".lean"
        if not 1 <= int(start) <= int(end) <= len((ROOT / source).read_text().splitlines()):
            raise ValueError(f"Invalid line range for {name}")
        groups[name.split(".")[0]].append(
            f"- [`{name}`](../{source}#L{start}-L{end})")
        seen.append(name)
    if seen != TARGETS.read_text().split() or set(groups) != set(TOPICS):
        raise ValueError("Lean output does not match the complete target list")
    lines = ["# Named Lean results", "",
             f"All {len(seen)} links are generated from declaration locations reported by Lean.",
             "These are selected theorems, including supporting lemmas. See [scope and assumptions](EVIDENCE.md).",
             "To regenerate after a source edit, run `python3 scripts/formal.py --write-index`.", ""]
    lines.extend(f"- [`{ns}`](#{ns.lower()}) · {desc} ({len(groups[ns])})"
                 for ns, desc in TOPICS.items())
    for ns in TOPICS:
        lines.extend(["", f"## {ns}", "", TOPICS[ns], "", *groups[ns]])
    return "\n".join(lines) + "\n"


def modules():
    paths = sorted((ROOT / "Geometry").glob("*.lean"))
    if not paths:
        raise ValueError("The Geometry directory is missing. Use a full checkout.")
    paths.extend([ROOT / "Geometry.lean", ROOT / "Challenge.lean"])
    for path in paths:
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b", text):
            raise ValueError(f"Review unexpected keyword in {path.name}")
        yield ".".join(path.relative_to(ROOT).with_suffix("").parts)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write-index", action="store_true", help="update the generated theorem links")
    p.add_argument("--replay", action="store_true", help="also use lean4export and Nanoda")
    p.add_argument("--lean4lean", action="store_true", help="also replay modules against imports")
    p.add_argument("--save-export", type=Path, metavar="FILE",
                   help="keep the Nanoda-checked stream from --replay in a new file")
    p.add_argument("--prebuilt", action="store_true",
                   help="advanced use only, assume already built modules on LEAN_PATH")
    args = p.parse_args()
    if args.save_export is not None:
        if not args.replay:
            p.error("--save-export requires --replay")
        if args.save_export.exists() or args.save_export.is_symlink():
            p.error("export destination must be a new file")
        if not args.save_export.parent.is_dir():
            p.error("create the export directory first")
    mods = list(modules())
    if args.prebuilt:
        env = []
    else:
        run("lake", "build", "Challenge")
        env = ["lake", "env"]
    version = run(*env, "lean", "--version", capture_output=True, text=True).stdout
    if "version 4.19.0," not in version:
        raise ValueError("Expected Lean 4.19.0")
    result = run(*env, "lean", "-DwarningAsError=true", "verification/Audit.lean",
                 stdout=subprocess.PIPE, text=True)
    doc = index(result.stdout)
    if args.write_index:
        DOC.write_text(doc, encoding="utf-8")
    elif DOC.read_text(encoding="utf-8") != doc:
        raise ValueError("Stale docs/THEOREMS.md, rerun with --write-index")
    print(result.stdout.splitlines()[-1], flush=True)

    if args.replay:
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "targets.ndjson"
            with f.open("wb") as out:
                run(*env, os.getenv("LEAN4EXPORT", "lean4export"), *mods, "--",
                    *TARGETS.read_text().split(), stdout=out)
            inventory = inspect(f, TARGETS)
            print("Export", inventory["target_count"], inventory["sha256"],
                  inventory["uncompressed_bytes"], inventory["axioms"], flush=True)
            with f.open("rb") as src:
                run(os.getenv("NANODA", "nanoda_bin"), "verification/nanoda.json", stdin=src)
            if args.save_export is not None:
                with f.open("rb") as src, args.save_export.open("xb") as out:
                    shutil.copyfileobj(src, out)
                print(f"Saved the checked export in {args.save_export}", flush=True)

    if args.lean4lean:
        # The pinned executable matches module prefixes. Passing the two
        # roots covers Geometry, every Geometry.* file and Challenge once.
        # Limit concurrent imports unless the caller explicitly set a value.
        settings = os.environ.copy()
        settings.setdefault("LEAN_NUM_THREADS", "2")
        for root in ("Geometry", "Challenge"):
            print(f"Rechecking {root} and its submodules against imports", flush=True)
            run(*env, os.getenv("LEAN4LEAN", "lean4lean"), root, env=settings)

    print("All requested checks passed.")


if __name__ == "__main__":
    main()
