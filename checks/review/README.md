# Reproduce the v0.1.2 additions

[Results and limitations](../../docs/REVIEW.md) · [Illustrated update](../../docs/Review.pdf) · [Project verification](../../verification/README.md)

Run from the root of the **extracted source tree** with Python assertions enabled. Running a script from the PDF collection will not work. The first two scripts need only Python 3.10 or later.

```sh
python3 checks/review/graphs/collision.py
python3 checks/review/case/verify_case.py
```

The first script checks four disjoint graph types, equal counts for design 1 on 10,080 labeled draws per population, the degree-two twins and all 36 nested single shapes. The second checks [one stored network](case/case.json) without training or NumPy. Compare its output with [case-results.txt](case/case-results.txt).

## Exact graph ranks

Use Python 3.12 and install [the pinned NumPy version](../../requirements.txt) in a virtual environment. The standard test suite includes the following checks.

```sh
export OPENBLAS_NUM_THREADS=1
python3 checks/review/graphs/verify_ranks.py
python3 checks/review/graphs/single.py
python3 -m unittest discover -s tests -v
```

[verify_ranks.py](graphs/verify_ranks.py) covers the 2,097,152 labeled graphs by orbits, checks the complement pairing and builds both four-word matrices. The first entry in each [certificate](graphs/rank-certificate.json) vector is its distinguished coordinate. These coordinates give a diagonal nonzero minor. The other 522 entries are the actual vector. Lower bounds modulo 65,521 and exact upper bounds agree. [single.py](graphs/single.py) uses those bases, so verify them first. It calculates rank gains for each additional law and for their stack. [Expected output](graphs/single.txt).

For independent elimination with the project's graph scorer and GMP, install a C++20 compiler and GMP with C++ headers. The second command checks the published full-rank controls with prime 2,147,483,629.

```sh
python3 checks/review/graphs/ranks.py .
python3 checks/review/graphs/controls.py .
```

Compare the [rank transcript](graphs/ranks.txt) and [control results](graphs/controls.txt). To regenerate the bases from scratch in a temporary directory, run the following from the repository root.

```sh
root="$PWD"
scratch=$(mktemp -d)
(cd "$scratch" && python3 "$root/checks/review/graphs/make_cert.py" "$root")
cmp "$scratch/rank-certificate.json" checks/review/graphs/rank-certificate.json
```

## Modular searches

These two longer runs use two threads. The source is a formatted transcription of the C++ supplied with the Claude Opus review, with command-line validation and consistency checks added. The integer products and sums in the projected rank calculations fit in binary64 for these primes because $522p^2<2^{53}$. This is a computational search subject to implementation and compiler assumptions.

```sh
scratch=$(mktemp -d)
g++ -O3 -march=native -ffast-math -std=c++20 -pthread checks/review/graphs/nested_four_sweep.cpp -o "$scratch/sweep"
"$scratch/sweep" 1000003 522
"$scratch/sweep" 1299709 518
```

Compare [the first run](graphs/1000003.txt) and [the second run](graphs/1299709.txt) except for timing. Giving an extra word such as `37bcdff` expands the search beyond nested questions. Our positive controls directly rank known successful designs. The two principal sweeps use only nested words. A modular deficit does not settle the [rational question](../../docs/CHALLENGES.md).

## Detection on additional networks

Use x86-64 Linux with Bash, g++, GMP, Python and NumPy. All six frozen weight files are included. The script prints a fresh temporary output directory and leaves the discovery, verification and comparison files there.

```sh
bash checks/review/transfer/replay.sh
bash checks/review/transfer/replay.sh alternate
```

The first run scans all 368,640 tagged cases. The alternate run reproduces the preliminary discrepancy. The checked outputs include the [main ledger](transfer/opportunities.csv), [main counts](transfer/counts.txt), [alternate ledger](transfer/alternate.csv) and [alternate counts](transfer/alternate.txt). The test suite separately compares the signed history, weights and tag of the independent example to the cohort files.

| First of 96 training seeds | Split 0 PCG64 seed | Split 1 PCG64 seed |
| ---: | ---: | ---: |
| 31122600 | 424242 | 535353 |
| 33122600 | 616161 | 626262 |
| 35122600 | 717171 | 727272 |

The first 16 networks of each batch are in `group-*.npz`, the remaining 80 in `rest-*.npz`. The five arrays per network have suffixes `w,e,b,o,r` for recurrence, input, bias, readout and output bias respectively. To train from scratch, install SciPy 1.17.0 alongside NumPy 2.3.5 and run `bash checks/review/transfer/replay.sh retrain`. Training uses single-threaded BLAS and may differ across systems. This option writes to a new temporary directory. The release comparison uses the supplied weights.

**Input histories.** For each model and split, [cases.py](transfer/cases.py) uses 64 deterministic histories selected by prefix parity, 128 changing agreement histories and 128 mixed histories. For a given split the same PCG64 stream generates agreement then mixed. Both signs apply to each history. For the alternate run, marked split 2 in its own files, the two seeds instead supply the two changing banks of a single split. It uses split 0's deterministic half. This is a different experiment, excluded from the main table.

**Ledger.** A row is keyed by split, model seed, bank and index. The index modulo 128 is the history number. Indices below 128 have negative tag. Cost is the fewest shared overwrites using the full interval. Columns `y,s` give the challenge and sign orientation. Columns `i,j` count from zero, with a negative index for an unused edit. Divide `vi,vj,lower` by $2^{48}$ for the overwrite values and witness margin bound. A miss flag is one when the named menu cannot achieve that cost. The independent checker uses a simpler pair of overwrites for its one example.

**Numerical limits.** [screening.cpp](transfer/screening.cpp) first takes approximate states for discovery. It replays every selected candidate from the exact stored weights and history using a 448-bit recurrence, then bounds final-step scores. Its negative screen is not a complete high-precision exclusion. [The isolated case](case/verify_case.py) uses a different calculation. Before the final step, the error in units of $10^{-160}$ starts at zero and satisfies $e' \le 12e+6$. The final step bounds individual products and encloses the hyperbolic tangent using integer arithmetic at scale $10^{12}$ with correctly rounded Decimal exponentials. It covers all real single edits and all $2(1+32m+496m^2)$ actions of cost at most two for a menu of size $m$.

Only the new detection cohort and the isolated case are reproduced here. The original calibration archives for the finite optimum in [Nine](../../papers/I/Nine.tex) and [Pooled](../../papers/II/Pooled.tex) are outside this release.
