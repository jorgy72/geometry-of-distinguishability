# Verification record

Prepared 29 December 2026. The checks below took place in a Linux x86-64 review environment. The project is a working research collection. This record reports executions, without implying peer review.

## Proof scope

- Project sources comprise 141 distinct modules under `Geometry/`, the aggregate import `Geometry.lean` and [the entry point](../Challenge.lean). The two original collections shared eleven modules. Their copies agreed before the imports were moved to the new namespace.
- The two original inventories listed 145 and 121 targets. They shared `Duplex.paired_control`. One new direct corollary, `Distinguishability.noHistogramRule`, brings the reviewed inventory to **266** named theorems. The count includes supporting lemmas.
- The open predicate `Distinguishability.Seven.NestedFour` is defined, never postulated. The automated inventory excludes it.
- Lean 4.19.0, toolchain commit `6caaee842e94`. [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) `c44e0c8ee63ca166450922a373c7409c5d26b00b` matches the Lake manifest.
- The initial build checked all project modules with warnings treated as errors against an existing dependency build. The subsequent axiom audit resolved every target and allowed only `propext`, `Quot.sound` and `Classical.choice`. The [theorem index](../docs/THEOREMS.md) uses source ranges reported by Lean.
- A separate Lake build compiled the required Mathlib modules and other dependencies from source with the pinned Lean toolchain. It produced all 143 project modules without warnings or errors. The 266-theorem axiom audit passed and reproduced the complete index, including the source locations.

### Reproducing the build

A clean Git clone used only the dependency builds from the source run. All nine package commits matched the manifest. The clone contained no previously compiled project modules and its search path excluded the earlier project directories.

Lean reported 3,355 modules in the environment importing `Challenge`. We compared the compiled files for all 143 project modules and 1,909 non-toolchain imports, including 1,675 Mathlib modules. Every one matched the reference build byte for byte. Both builds used the same 1,303 modules supplied with the Lean toolchain. This comparison concerns these specific builds on Linux.

## Export and Nanoda

The reference export below comes from the initial build. Running `python3 scripts/formal.py --replay --lean4lean --save-export proofs.ndjson` from the clean checkout reproduced the same bytes. Nanoda accepted both streams. [The scanner](../scripts/exportscan.py) confirmed each target occurs as a theorem and inspected the declared axioms. Nanoda checked the same uncompressed byte stream.

| Item | Recorded value |
| --- | --- |
| [lean4export](https://github.com/leanprover/lean4export/tree/bae5a4a9c1cddec1fd97a82907cb5be9da884b2d) | `bae5a4a9c1cddec1fd97a82907cb5be9da884b2d` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) | `7aa17cf6d5aca6a298db935f5a317076db2d1e25` |
| Export format | Newline-delimited JSON 3.1.0 |
| Export size | 205,315,594 bytes |
| Export SHA-256 | `4c1ea93897efc7e0e336121066825ce014ada215c9c707ce112f02b6993bd8a2` |
| Target list SHA-256 | `3da0f9ee721f50424bda9f6028dda9bec1528f2d0ae6478760842d980d9d39ba` |
| Nanoda result | **27,907 declarations checked with no errors** |

The declaration count includes the library dependencies required by the export. We also rebuilt Nanoda from the pinned source and lockfile with Rust 1.100.1. The new binary accepted the complete export. As a negative control, we isolated the prefix through the first theorem. Nanoda accepted the original prefix of 38 declarations and rejected the same prefix after we replaced the theorem's proof term with its type. The large export is regenerated on demand. The hash identifies this execution. Declaration ordering and tool versions can change serialized output. Recheck the actual terms and the target list when comparing different builds.

## Lean4Lean

An early development run used [Lean4Lean](https://github.com/digama0/lean4lean/tree/c0273e3c2de46a7de695fca618376a5b9aa84489) at `c0273e3c2de46a7de695fca618376a5b9aa84489` with **four local resource limits** in `Lean4Lean/TypeChecker.lean` raised from 1,000 to 5,000,000. The original proof of `Twenty.nPool` exceeded the stock checker's reduction limit. We split [the proof](../Geometry/Scores.lean) into shorter lemmas and preserved its statement. The revised module passed with the unmodified executable. The full replay then passed for both module roots using that same stock executable. No increase in checker limits is required.

The executable accepts a module-name prefix. The current helper gives it `Geometry` and `Challenge` to cover the whole project. Both calls passed in the clean checkout. They recheck project declarations against the imported libraries, which therefore remain part of the trust boundary for this check.

### A limitation of the optional fresh replay

We also tried `lean4lean --fresh Challenge`. That mode starts with an empty environment and attempts to check imports as well. The pinned checker stopped at `invalid form for primitive def Nat.gcd`. The following command reproduced the error with only the standard library, without loading the project.

```sh
"$LEAN4LEAN" --fresh Init.Data.Nat.Gcd
```

The success reported above is for ordinary Lean4Lean module replay. We did not change its primitive checks. See [the relevant source](https://github.com/digama0/lean4lean/blob/c0273e3c2de46a7de695fca618376a5b9aa84489/Lean4Lean/Primitive.lean#L77-L83).

## Fresh replay using the Lean kernel

The Lean team's [lean4checker v4.19.0](https://github.com/leanprover/lean4checker/tree/e11f65c651edd58d68ba260015d2bfde5102cd7f) at `e11f65c651edd58d68ba260015d2bfde5102cd7f` passed both `--fresh Init.Data.Nat.Gcd` and `--fresh --verbose Challenge`. The latter used the reference modules compared above and completed in about 30 minutes on this host.

This program starts with an empty environment and uses [Lean's own kernel](https://github.com/leanprover/lean4checker/blob/e11f65c651edd58d68ba260015d2bfde5102cd7f/Lean4Checker/Replay.lean#L158-L176) to replay safe, nonpartial declarations across the project and its imports. It skips unsafe and partial declarations, including generated code. It accepts axiom declarations as assumptions. The target audit separately checks which axioms the selected theorems depend on. See the [reproduction steps](README.md#a-separate-replay-with-the-lean-kernel).

## Finite and document checks

Reference versions were Python 3.12.14, NumPy 2.3.5, GCC 14.2.0, GMP and pdfTeX from TeX Live 2025/dev. Assertions were enabled. The [commands](README.md) give entry points for independent replay.

| Check | Observed result |
| --- | --- |
| Subset enumeration | 2,048 subsets per graph, all histogram entries equal, 1,728 versus zero optimal orders |
| Regular graphs | All 249 classes on 2 through 10 vertices checked, including complements |
| Two induced questions on the eleven-vertex pair | Optimal fixed and adaptive success both 1,171/2,310 |
| Spin matrices | First differences through order 16 agree with the three archived coefficient rows |
| Small graph populations | 49 rational certificates and critical relations, five paired and four mixed cases |
| Unrestricted pairs | 23,730 shapes, eight exceptional supports, rank at most 878 on 882 central types for three pairs |
| Successful designs | Full rank 1,044 verified by two counting implementations with primes 65,521 and 1,000,003 |
| First four words of the five nested pairs | Exact rational rank 1,034, nullity 10 |
| [Complement example](../docs/COLLISION.md) | Two disjoint supports of 307 types. All four joint laws and the separate edge counts agree. The fifth law differs at 160 outcomes. Exact ranks 516, 517 and 521 reproduce every weight. |
| Extreme populations | 2,435 and 3,871 signed sums vanish, checked on 964 and 777 weighted masks |
| Lower exclusions | 12,346 eight-vertex types and 274,668 nine-vertex types, including 151 and 6,139 failures respectively |
| Twenty questions | 586,115 gate records, 1,048,576 states, 999 tests used by the concrete tree, 87,732 correct guesses |
| Documents | 17 drafts with 315 pages and 30 drafts with 529 pages. Two passes per document. All 844 manuscript pages contained extractable text. |

The [evidence guide](../docs/EVIDENCE.md) identifies the reductions and interpretations that still require mathematical judgment. The computer checks establish the finite assertions encoded by the programs.

## Packaging checks

The offline tools were exercised in Chromium at desktop, tablet and phone widths down to 320 pixels. In addition to [the preset tests](../tests/design.test.cjs), 19 intermediate ranks from additional designs agreed with a separate Python implementation at the same prime. These additional cases were spot checks.

The source checker rejected ten deliberately damaged copies. The changes included a missing module, a proof placeholder, a bad link, a changed population weight and a truncated evidence file. The original copies passed. We also ran the finite replays with the pinned NumPy in a clean Python virtual environment.

The citation file validated against the [Citation File Format 1.2.0 schema](https://github.com/citation-file-format/citation-file-format/blob/1.2.0/schema.json). The workflow passed actionlint 1.7.7 locally. See [GitHub Actions](https://github.com/jorgy72/geometry-of-distinguishability/actions) for the hosted runs and their exact revisions.

## Follow-up in v0.1.2

The [new checks](../checks/review/README.md) concern two rank certificates, a four-graph collision, the effects of extra single questions and a separate network transfer experiment. The Lean declarations and theorem inventory are unchanged. The new results are computational and have no Lean proof in this release. The two longer modular searches and the cohort replay are manual checks. Their [scope and negative results](../docs/REVIEW.md) are part of the record.

[Reproduction instructions](README.md) · [Evidence scope](../docs/EVIDENCE.md) · [Overview](../README.md)
