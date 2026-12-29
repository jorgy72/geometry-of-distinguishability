"""Build one or more review drafts into build/papers using pdfLaTeX."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "papers"


def select(names):
    all_papers = sorted(PAPERS.glob("*/*.tex"))
    if not names:
        return all_papers
    result = []
    for name in names:
        hits = [p for p in all_papers if name in {p.stem, f"{p.parent.name}/{p.stem}"}]
        if len(hits) != 1:
            raise SystemExit(f"Unknown or ambiguous title {name!r}. Use a path such as I/Probe.")
        result.append(hits[0])
    return result


def build(p, dest):
    target = dest / p.parent.name / p.with_suffix(".pdf").name
    target.parent.mkdir(parents=True, exist_ok=True)
    print(f"Building {p.relative_to(PAPERS)}", flush=True)
    with tempfile.TemporaryDirectory() as d:
        for _ in range(2):
            result = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
                 "-file-line-error", f"-output-directory={d}", p.name],
                cwd=p.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if result.returncode:
                raise SystemExit(result.stdout.decode(errors="replace")[-2400:])
        output = result.stdout.decode(errors="replace")
        issues = [s for s in output.splitlines() if "undefined references" in s or
                  "multiply defined" in s or "Overfull" in s]
        if issues:
            print("\n".join(issues))
            if any("Overfull" not in issue for issue in issues):
                raise SystemExit("Unresolved or duplicate references")
        source = Path(d) / target.name
        if source.read_bytes()[:5] != b"%PDF-":
            raise ValueError("Expected a PDF")
        shutil.copyfile(source, target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("titles", nargs="*", help="stems such as Eleven Laws or I/Probe")
    parser.add_argument("--out", type=Path, default=ROOT / "build/papers")
    opts = parser.parse_args()
    chosen = select(opts.titles)
    if not chosen:
        raise SystemExit("No manuscript sources found")
    for paper in chosen:
        build(paper, opts.out.resolve())
    print(f"Built {len(chosen)} PDFs.")
