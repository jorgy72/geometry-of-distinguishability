# What is established, and how?

This collection asks when identical measurements force the same decision. Each result specifies its own measurements. A proof about the histogram of a single random subset does not settle a question about two answers taken together.

## How to read the evidence

| Level | Scope |
| --- | --- |
| Lean | The precise theorem, with every hypothesis in its declaration. The [index](THEOREMS.md) includes supporting lemmas. Independent replay is described in [the record](../verification/REPLAY.md). |
| Paper argument with finite checks | The programs establish claims about specified finite inputs. Reductions, optimality arguments and the interpretation of the outputs require reading the argument. |
| Manuscript argument | A proposed proof for review. A numerical check of special cases cannot verify its general conclusion. |
| Empirical report | Evidence for a specified model, intervention, dataset and threshold. Check separately which results were tested on new cases. |
| Open question | An invitation to investigate. A definition of a proposition carries no claim of proof. |

## Two graphs on eleven vertices

[The score functions](../Geometry/Diamonds.lean#L34-L50) use bits 0 through 10 to represent subsets. The formula for each graph is a sum of products of endpoint indicators. [`Diamonds.separation`](../Geometry/DiamondResult.lean#L107-L110) proves equal joint counts by size and score, along with existence of a maximizing chain on A and nonexistence on B. The proof checks a finite bijection by reduction.

[`Distinguishability.noHistogramRule`](../Challenge.lean#L34-L42) is a direct corollary. An arbitrary predicate of the histogram has to give the same answer on both inputs. Even an arbitrarily expensive rule therefore fails on at least one graph.

[The independent count](../demo.py) finds 1,728 optimal orders on A and none on B. [The extended replay](../checks/eleven.py) also checks the adjacency polynomials, all 249 regular graph classes of orders two through ten, the two-query experiment and the trace differences through power sixteen. It uses the [graph6 records](../checks/data/regular-through-10.g6) described in [Eleven](../papers/II/Eleven.tex#L103-L125). The minimality comparison here is restricted to **regular simple graphs**. The general formulas for the transverse-field Hamiltonian need the accompanying mathematical argument. This is a finite matrix calculation, with no experimental physics claim.

## Two binary experiments on 1,048,576 states

[`Twenty.result`](../Geometry/Million.lean#L40-L44) gives the dimensions and two witnesses. Read [`Twenty.Witness`](../Geometry/Million.lean#L21-L28) for exactly what is required of them. The pairwise laws agree in both directions, across tests and across states. All 36,925,256 tests are balanced.

| Measurement | A | B | Basis |
| --- | ---: | ---: | --- |
| Minimum worst-case adaptive depth | 20 | 520 | Lean |
| Minimum number of tests fixed in advance | 577 | 32,140 | Lean |
| Correct guesses with 20 tests | 1,048,576 | At least 87,576 and at most 87,924 | Lean |
| Sharpened optimum for the specified construction at depth 20 | 1,048,576 | 87,732 | [Score](../papers/I/Score.tex) and [finite replay](../checks/score.py) |

The last row uses the specified construction and the proof of the upper relaxation in Score. The C++ replay executes the numbered-test tree on every state and obtains the lower bound. Separate Python and C++ recurrences evaluate the upper bound. The code cannot establish on its own that a relaxation covers every admissible strategy. Some scripts print earlier bounds as intermediate checks. The final replay also evaluates the depth-519 refinement of 1,046,778 correct guesses.

## When single observations and pairs differ

[The extreme examples](EXTREMES.md) concern **mixtures of graph types**, and use separate histograms for every set pair. With one fixed graph the inverse problem changes. With two observations on each draw it changes again.

The [Laws replay](../checks/replay.py) checks the finite ranks, signed relations, rational bounds and the exclusion of three unrestricted pairs. It checks 49 gap certificates, five further paired cases and four mixed cases. The [four-versus-five question](CHALLENGES.md) remains open here. The observations are exact probability distributions. A sample-complexity or noise-stability result would require additional work.

[Dimension](../papers/II/Dimension.tex) studies the growth of the rank of these measurements. The [constant calculation](../checks/code/rank_constant.py) checks finite evaluations of the proposed formula, including $1/6$, $1/8$, $1/48$ for single queries and $13/10080$ for two induced queries. It does not prove the asymptotic estimate.

## Other formal results and their limits

- [`Timing.Table.extremal`](../Geometry/TimingResult.lean#L12-L21) proves a quadratic case lower bound and constrains equality under its barrier and mixture assumptions. Keep those assumptions when using [Timing](../papers/I/Timing.tex).
- [`SumDial.firstThreshold`](../Geometry/FirstDelay.lean#L96-L99) gives a threshold for the defined walk. Its symbols have the meanings supplied by that development.
- [`Coedit.realization`](../Geometry/NetworkResult.lean#L44-L54) treats a specified recurrent construction. Read the hypotheses on the histories, menus and tolerance. The more general interval and precision claims in [Edits](../papers/II/Edits.tex) are arguments on paper. [The tile check](../checks/code/paired.py) verifies particular integer inequalities.
- The other reviewed scopes can be located by namespace in [the theorem index](THEOREMS.md). A matching topic or file name alone never establishes a manuscript theorem.

## Results that constrain the interpretation

1. **Failed numerical certificate.** A compressed numerical optimization suggested a seven-vertex gap for paired induced counts plus all single bilinear laws near 0.2470295981. Its certificate failed. The full system gave matching rational bounds near 0.24700804138. [The checker](../checks/code/mixed_two.py) uses the latter. This is a different specification from the unrestricted single-query gap.
2. **Failed shortcut.** Deleting the fifth word of the displayed nested solution loses ten dimensions over the rationals. The [explicit complement example](COLLISION.md) witnesses the loss of information in this design. No conclusion follows for other four-word designs. Four sampled restrictions to a common optimum curve also failed to produce an extreme ten-vertex example. That search supplies no impossibility theorem.
3. **Selected network example.** The six-probe coincidence in [the first Probe report](../papers/I/Probe.tex) uses a selected bank and restricted menus. Two probes outside those menus each solve the selected bank. The Gram equalities fail on the full history population.
4. **Incomplete precision replay.** An additional audit of an older numerical cohort stopped after 120 of 144 complete packets. Treat that audit as partial. The training files and unfinished transfer draft for those earlier cohorts remain outside the public collection. This release does not reproduce the original 192- or 480-network optimization from scratch.
5. **Transfer of the fitted settings.** The [new detection test](REVIEW.md#what-transferred-to-new-networks) includes all 288 additional networks, a replay of the selected gains and a separately checked failure. The initial screen was approximate. Its negative classifications were not all recomputed at high precision.
6. **No four-pair solution found.** The [two examples](REVIEW.md#what-the-missing-directions-hide) have exact rank 1,035. The broader searches use finite fields. Their failure to reach full rank leaves the rational question open. The extra single laws use more observations than the challenge permits.

## Provenance

Michael Jorgensen directed this AI-assisted research project. AI systems contributed to problem selection, conjectures, proofs, code, checks, criticism and drafting. Rediscovery is possible. [Sources](../papers/II/Sources.tex) and the references in individual drafts record related work and priority risks. A checker can establish validity of a formal derivation within its assumptions. It cannot assess originality, importance or whether a human interpretation matches the formal statement.

[Reproduce the checks](../verification/README.md) · [All drafts](PAPERS.md) · [Overview](../README.md)
