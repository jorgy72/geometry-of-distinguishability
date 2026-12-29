# Reproduce the results

Run commands from a full checkout or an extracted source ZIP. The examples use a Linux shell. The [replay record](REPLAY.md) lists versions and observed results. The [evidence notes](../docs/EVIDENCE.md) explain what each check establishes.

## A first check without installing packages

```sh
python3 demo.py
python3 checks/collision.py
python3 scripts/check_release.py
```

Python 3.10 or newer suffices for these three commands. The demo checks all 2,048 subsets in each graph, then reports 1,728 and zero optimal orders. The [population counter](../checks/collision.py) checks a concrete ambiguity between two disjoint graph populations. The source check compares the graphs, diagram, winning path, theorem and paper inventories, import reachability, local documentation links and [input hashes](inputs.sha256). It checks references inside this repository. It does not contact external sites or check proofs.

Download [the graph explorer](../explore.html) or [the design checker](../design.html) and open the file in a browser with JavaScript enabled. No server or network is needed. GitHub displays the source of HTML files.

To verify the JavaScript rank engine, run `node tests/design.test.cjs` with a recent Node.js (tested with Node 24). Regenerate the standalone checker after edits with `python3 scripts/design_page.py`. The [source templates](../web/design.template.html) and [rank code](../web/rank.js) are local. Neither HTML tool needs Node.js to run in a browser.

## Check the v0.1.2 additions

Run `python3 checks/review/graphs/collision.py` and `python3 checks/review/case/verify_case.py` with the standard library. With NumPy installed, the unit suite below also checks the rank certificates, all 36 single laws, the detection table, every weight file and the link between the standalone case and the frozen cohort. The [follow-up guide](../checks/review/README.md) gives the two longer modular searches, the full 288-network replay, the alternate input protocol and optional retraining instructions.

To regenerate the [illustrated update](../docs/Review.pdf) and the small graph diagram, run `python3 scripts/review.py` with ReportLab and the Liberation fonts. The renderer looks for Liberation in the Debian system font directory.

## Build and audit the Lean proofs

Install [Elan](https://github.com/leanprover/elan) and Git. The [toolchain file](../lean-toolchain) selects Lean 4.19.0. The [Lake lockfile](../lake-manifest.json) pins the exact dependency commits. Use a new checkout for a clean audit. The initial dependency download needs network access, and a source build can take considerable time and disk space.

```sh
elan toolchain install "$(cat lean-toolchain)"
lake build Challenge
python3 scripts/formal.py
```

Both project libraries treat Lean warnings as errors. The Python command also runs the Lake build, so it is sufficient on its own after setup. It then runs [Audit.lean](Audit.lean) with warnings as errors. The audit rejects duplicate entries, missing declarations, declarations outside the project, non-theorems and dependencies on axioms beyond `propext`, `Quot.sound` and `Classical.choice`. It also emits declaration locations. The script checks the committed [theorem index](../docs/THEOREMS.md) against those locations.

If the Mathlib binary cache is unavailable, set `MATHLIB_NO_CACHE_ON_UPDATE=1` before the first build to compile dependencies from source. This still needs access to the pinned dependencies. For a smaller optional cache download with Bash, the workflow uses only directly imported Mathlib modules and their dependencies.

```bash
export MATHLIB_NO_CACHE_ON_UPDATE=1
mapfile -t modules < <(awk '/^import Mathlib\./ { print $2 }' Geometry/*.lean | sort -u)
lake exe cache get "${modules[@]}"
```

If the optional cache command fails, the build can still compile missing modules. The `--prebuilt` flag on `scripts/formal.py` trusts an already populated `LEAN_PATH`. It is reserved for reuse of verified build products. Omit it for an ordinary checkout.

## Run the finite checks

The tested configuration uses Python 3.12, NumPy 2.3.5, a GNU C++20 compiler with 128-bit integer support, and GMP with its C++ headers. For example, on Ubuntu 24.04 use the following commands.

```sh
sudo apt-get install python3-venv g++ libgmp-dev
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1
python3 -m unittest discover -s tests -v
```

Leave assertions enabled. Run Python without `-O` or `PYTHONOPTIMIZE`. Set `CXX` to the executable name of an equivalent compiler if needed. The replay programs build in temporary directories. Use a writable `TMPDIR` with space for temporary matrices and executables.

| Command | Main check |
| --- | --- |
| `python3 checks/eleven.py` | Regular graph census, Lean permutation data, hidden labels, exact transverse-field coefficients |
| `python3 checks/replay.py` | Small graph populations, rational certificates, two successful fixed designs |
| `python3 checks/code/complement.py` | Reconstruct the [307 weights](../docs/COLLISION.md) from the constraints and check the exact ranks |
| `python3 checks/replay.py --full` | Also reconstruct tables with C++, check rational ranks and ticket counts, test a second prime and exclude three pairs |
| `python3 checks/extremes.py` | Nine- and ten-vertex populations, induced subgraphs and two-query classification |
| `python3 checks/extremes.py --full` | Also check the eight- and nine-vertex lower bounds |
| `python3 checks/score.py` | Numbered-test strategy, recurrence tables and budget refinements on a little-endian host |
| `python3 checks/code/rank_constant.py` | Selected exact constants in Dimension |
| `python3 checks/code/paired.py` | Ten-tile interval calculation in Edits |

The longer checks include an enumeration of 274,668 graph types, a million-state tree replay and exact elimination of integer matrices. Run them sequentially on a memory-constrained machine. For custom four-word submissions see [the challenge guide](../docs/CHALLENGES.md).

## Build the drafts

On Ubuntu, install `texlive-latex-extra`, `texlive-pictures`, `texlive-fonts-recommended` and `lmodern`. Each draft uses its own collection's `dx.sty`. The script runs pdfLaTeX twice with shell escapes disabled.

```sh
python3 scripts/papers.py Eleven Laws
python3 scripts/papers.py
```

The first command builds just those two documents. The second builds all 47 in `build/papers/`. For a title shared by two collections, specify `I/Probe` or `II/Probe`. All sources are listed in [the reading guide](../docs/PAPERS.md).

The [two-page brief](../docs/Brief.pdf) is independent of the TeX collection. The committed copy needs no extra packages to read. To rebuild the vector PDF, install ReportLab 4.4.9 and run `python3 scripts/brief.py`. Its diagram comes from the same graph data as the README.

## Independent proof replay

These optional checks need additional external programs. Use a separate directory for each tool and return to the project root before running the replay. The [record](REPLAY.md) gives the revisions and the scope of each check. The tools are not vendored here.

1. Build [lean4export](https://github.com/leanprover/lean4export) with `lake build lean4export`. Set `LEAN4EXPORT` to the absolute path of `.lake/build/bin/lean4export`.
2. Build [Nanoda](https://github.com/ammkrn/nanoda_lib) with `cargo build --release --locked --bin nanoda_bin`. Set `NANODA` to the absolute path of `target/release/nanoda_bin`.
3. For module replay, build [Lean4Lean](https://github.com/digama0/lean4lean) with `lake build lean4lean`. Set `LEAN4LEAN` to the absolute path of `.lake/build/bin/lean4lean`. See [the stock checker notes](REPLAY.md#lean4lean) first.

```sh
python3 scripts/formal.py --replay
python3 scripts/formal.py --lean4lean
```

Combine the two flags to run everything with one audit. Executables on `PATH` can be used in place of the three variables. The first replay inventories the exported proof stream and passes that exact stream to Nanoda with [the restricted axiom list](nanoda.json). The second rechecks the new declarations of the project modules against their imports. These are separate procedures. Imported libraries are part of the trust boundary for the second.

To keep the exact proof stream after a successful Nanoda check, choose a new file in an existing directory. The uncompressed reference export takes about 205 MB. The replay also needs temporary space for a copy. Large exports are excluded from Git by default.

```sh
python3 scripts/formal.py --replay --save-export proofs.ndjson
sha256sum proofs.ndjson
```

### A separate replay with the Lean kernel

For Lean 4.19.0 the Lean team provided [lean4checker at tag v4.19.0](https://github.com/leanprover/lean4checker/tree/v4.19.0) as a separate executable. Build it in its own checkout with `lake build lean4checker`. Set `LEAN4CHECKER` to the absolute path of `.lake/build/bin/lean4checker` in that checkout. Then run the following in this project after the standard build.

```sh
lake env "$LEAN4CHECKER" --fresh --verbose Challenge
```

This loads the entry point and its imports, then submits their safe, nonpartial declarations to Lean's own kernel in a fresh environment. It can take considerably longer than replaying the project against its imports. An axiom declaration accepted by a kernel is still an assumption, so keep the target audit. The similarly named Lean4Lean uses a separate implementation and has [a limitation in its own fresh mode](REPLAY.md#a-limitation-of-the-optional-fresh-replay).

## GitHub checks

[The workflow](../.github/workflows/verify.yml) builds the standard Lean audit, validates sources, runs the finite checks and generates the draft PDFs. The optional external checkers are documented separately. GitHub Actions uses read-only repository permissions. It does not publish a release or deploy a site.

[Replay record](REPLAY.md) · [Contribution guide](../CONTRIBUTING.md) · [Overview](../README.md)
