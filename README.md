# Geometry of Distinguishability

**Can two experiments agree on every count you see, yet demand different decisions?**

Start with [`Challenge.lean`](Challenge.lean). Its first part proves a counterexample. Its second part states a question about seven vertices that we have left open. You can try either example without installing Lean.

[Two-page PDF](docs/Brief.pdf) · [Explore the graphs](#two-graphs-one-histogram) · [Try the open problem](docs/CHALLENGES.md) · [Browse the proofs](docs/THEOREMS.md) · [Read the drafts](docs/PAPERS.md) · [Verify](verification/README.md)

## Two graphs, one histogram

Pick any number of vertices. Draw a subset of that size uniformly at random and count the edges inside it. On graphs A and B, **every possible answer has the same probability**, at every size.

Now add vertices one at a time. Can you keep the largest possible number of internal edges at *every* step?

![The two best four-vertex subsets in A are disjoint. In B they share vertex 9.](docs/best-sets.svg)

*Only the edges inside the best four-vertex sets are drawn. Each full graph has 11 vertices and 22 edges.*

**A has 1,728 winning orders. B has none.** In B, every best four-set includes vertex 9. Every best seven-set excludes it. Once you have picked 9 you cannot take it back. The histograms tell you how many choices tie for first place. They lose track of which choices fit together.

Open [`explore.html`](explore.html) locally to try all twelve sizes, or run the independent count with Python 3.10 or newer.

```sh
python3 demo.py
```

[Lean proves](Geometry/DiamondResult.lean#L107-L110) the matching histograms, existence in A and impossibility in B. [The Python demo](demo.py) counts all 1,728 orders by checking the 2,048 subsets of each graph and adding up paths through the maximizing sets.

## A question to solve

Suppose a randomly relabeled graph on **seven** vertices is drawn from an unknown population. Each query counts edges between two sets. You may see two answers together on the same draw. Can you recover the population using **four** such joint distributions if, within every query, one set must contain the other?

Four pairs suffice with unrestricted sets. Five work with the containment rule. Dropping the fifth from that design leaves a surprising ambiguity. [Two populations of 307 graph types each](docs/COLLISION.md) share no graph types at all, yet the first four pairs see identical distributions. Even their edge-count histograms match.

Open [the offline design checker](design.html) locally. Switch between **Four nested** and **Five nested** to watch the ambiguity disappear, then try your own questions. The [challenge guide](docs/CHALLENGES.md) gives the exact model and submission instructions. A solution, a counterexample to a step or an earlier reference is welcome.

## What changed in v0.1.2

[Four-page illustrated update](docs/Review.pdf) · [Evidence and limitations](docs/REVIEW.md) · [Reproduce the new results](checks/review/README.md) · [Browse the 47 PDFs](https://github.com/jorgy72/geometry-of-distinguishability/tree/reading-v0.1.2)

**Two designs tie on rank. They lose different information.** Both reach 1,035 out of 1,044. For one, even every possible single nested question leaves six dimensions unresolved. For the other, two additional single questions suffice for full recovery. Those questions require extra observations. The original four-pair question remains open.

![Two equal mixtures on four graphs. Only B1 has two degree-two vertices with the same neighbors, shown in gold.](docs/twins.svg)

Design 1 gives exactly the same four joint distributions for A and B. Only B can produce the highlighted twins. Try **Design 1** and then **Design 1 + twin test** in the [offline checker](design.html).

**The fitted network settings can fail on new inputs.** On one stored network, writing −1 and 19/27 into two coordinates works. Neither the fitted 15 settings nor 174 equally spaced settings work at the same cost. The [standalone check](checks/review/case/verify_case.py) uses only Python's standard library. The [full test](docs/REVIEW.md#what-transferred-to-new-networks) includes 288 additional networks, all frozen weights and the failed comparisons.

## Other ways into the project

| Question | Result in this collection | Evidence |
| --- | --- | --- |
| How much can identical pairwise measurements hide? | Two experiments with 1,048,576 states each need 20 and 520 adaptive tests, respectively. | [Lean statement](Geometry/Million.lean) · [Score replay](checks/score.py) |
| Can single-query laws hide the answer completely? | Two graph populations give opposite answers with certainty, even at a fixed edge count on ten vertices. | [Derivation and exact certificates](docs/EXTREMES.md) |
| How does the number of measurements scale? | A proposed asymptotic dimension formula, with finite examples and exact constants. | [Manuscript](papers/II/Dimension.tex) · [Constants](checks/code/rank_constant.py) |

## Review and reproduce

```sh
lake build Challenge
python3 scripts/formal.py
```

The Lake project pins Lean and Mathlib 4.19.0. The [verification guide](verification/README.md) covers setup, finite checks, PDF builds and independent proof replay. The [index](docs/THEOREMS.md) links to 266 named theorems, including supporting lemmas. The [scope notes](docs/EVIDENCE.md) distinguish the formal statements from arguments on paper, computer calculations and empirical reports.

## Credit and reuse

Michael Jorgensen developed this collection with substantial AI assistance. The manuscripts are working drafts. No claim of priority or peer review is made. To cite a result, name the manuscript, Lean declaration or certificate and include the version or commit you checked. See the [citation record](CITATION.cff) and [contribution guide](CONTRIBUTING.md).

Copyright © 2026 Michael Jorgensen. Two licenses apply to different parts of this collection.

| Material | License |
| --- | --- |
| Lean proofs, programs, interactive demos, TeX style files, build and verification tools | [Apache License 2.0](LICENSE) |
| Manuscripts, documentation, figures, research data and certificates | [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt) |

For example, if you adapt a figure, credit Michael Jorgensen, link to this repository and [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and describe your changes. The licenses apply only where rights exist. Mathematical facts remain free to use. Third-party material and dependencies retain their own terms.

The single-file entry point takes inspiration from [constantterm/gln](https://github.com/constantterm/gln). No affiliation is implied.
