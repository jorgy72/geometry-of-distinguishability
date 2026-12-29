# Reading the collection

The two collections contain 47 completed TeX drafts, totaling 844 pages in the reference build. They include working notes, empirical reports and overlapping stages of arguments. Counts of documents or Lean declarations do not measure independent discoveries.

[Browse the v0.1.2 reading copies](https://github.com/jorgy72/geometry-of-distinguishability/tree/reading-v0.1.2) · [Download all PDFs](https://github.com/jorgy72/geometry-of-distinguishability/archive/refs/heads/reading-v0.1.2.zip) · [Illustrated update](Review.pdf)

The [seven-vertex study](../papers/II/Laws.tex) now compares two equally ranked designs. The [pooled study](../papers/II/Pooled.tex) adds the frozen-menu failure. The [earlier nine-setting study](../papers/I/Nine.tex) makes the finite scope explicit on its first page.

## Suggested routes

- **An example you can draw.** Read the first four pages of [Eleven](../papers/II/Eleven.tex), then compare the two graphs in the [offline explorer](../explore.html).
- **A problem to work on.** Begin with [Laws](../papers/II/Laws.tex) and the [seven-vertex question](CHALLENGES.md). The [nine- and ten-vertex note](EXTREMES.md) covers later calculations.
- **Adaptive testing.** Start with [Twenty](../papers/I/Twenty.tex) and follow with [Score](../papers/I/Score.tex). The latter sharpens an earlier bound. See the [scope notes](EVIDENCE.md).
- **Verification.** Cross-check [the Lean index](THEOREMS.md) against the precise definitions before interpreting a draft's prose.
- **Existing literature.** [Sources](../papers/II/Sources.tex) records comparisons and priority risks. It is a working map. Individual drafts contain more specific references.

## Build a reading copy

Run these commands at the repository root after [installing the TeX requirements](../verification/README.md#build-the-drafts).

```sh
python3 scripts/papers.py Eleven Laws
python3 scripts/papers.py Twenty Score
python3 scripts/papers.py I/Probe II/Probe
```

Omit the titles to build all documents. Look in `build/papers/I/` and `build/papers/II/`. After a successful GitHub Actions papers job, its `review-drafts` artifact also contains the PDFs. The two Probe files require a collection prefix.

These sources preserve the research sequence. Some drafts refer to an earlier directory structure and to files outside this release. The current [verification guide](../verification/README.md) specifies which computations are bundled and where they live. Page counts may vary by TeX distribution.

### Where earlier file references lead

The table gives starting points for named parts of the drafts. A link to a Lean file covers its exact declarations. The papers can contain additional assertions. Earlier scripts, search traces and training data without a corresponding entry in the [verification guide](../verification/README.md) may be absent.

| Drafts | Start here |
| --- | --- |
| Twenty and Score | [Twenty theorems](THEOREMS.md#twenty), [strategy replay](../checks/score.py) and [the bounds side by side](EVIDENCE.md#two-binary-experiments-on-1048576-states) |
| Price and Timing | [Prices](THEOREMS.md#prices), [Simple](THEOREMS.md#simple), [Timing](THEOREMS.md#timing) |
| Eleven | [Diamonds](THEOREMS.md#diamonds), [regular graph records](../checks/data/regular-through-10.g6) and [census](../checks/eleven.py) |
| Laws and Dimension | [Law certificates](../checks/replay.py), [dimension constants](../checks/code/rank_constant.py), [later extreme examples](EXTREMES.md) and [a failed design](COLLISION.md) |
| Blind | [Marked trajectories](THEOREMS.md#marked) |
| Networks, Edits and the second Probe | [Mirror](THEOREMS.md#mirror), [Coedit](THEOREMS.md#coedit) and [paired arithmetic](../checks/code/paired.py) |
| Sums and Alternating | [SumDial](THEOREMS.md#sumdial), including [the first threshold](../Geometry/FirstDelay.lean#L96-L99) |

## Collection I

17 files · 315 pages

### Identifying a hidden state

| Source | Title | Pages |
| --- | --- | ---: |
| [Twenty](../papers/I/Twenty.tex) | Twenty questions with identical pairwise geometry | 14 |
| [Score](../papers/I/Score.tex) | The exact score of twenty questions | 17 |
| [Price](../papers/I/Price.tex) | The price of hiding a linear identification gap | 21 |
| [Rank](../papers/I/Rank.tex) | The cost of changing a binary experiment without changing distances | 14 |
| [Panel](../papers/I/Panel.tex) | The price of an identifying panel through centered even moments | 12 |
| [Slack](../papers/I/Slack.tex) | How much can a nearly perfect identifying panel hide? | 18 |
| [Lists](../papers/I/Lists.tex) | List concentration under matched Boolean marginals | 22 |
| [Tensor](../papers/I/Tensor.tex) | The cost of reconstructing Boolean moments at the ends of the cube | 12 |
| [Sections](../papers/I/Sections.tex) | Prime powers and the cost of a universal integer reconstruction | 15 |
| [Width](../papers/I/Width.tex) | How many tests can hide a different cover number? | 16 |

### Choices at multiple budgets

| Source | Title | Pages |
| --- | --- | ---: |
| [Timing](../papers/I/Timing.tex) | When every budget looks the same, who can keep the tests they buy? | 25 |
| [Square](../papers/I/Square.tex) | How few cases can conceal a failure of nesting? | 21 |
| [Switches](../papers/I/Switches.tex) | Scale-two Hamming cubes in de Bruijn words | 10 |

### Recurrent experiments

| Source | Title | Pages |
| --- | --- | ---: |
| [Probe](../papers/I/Probe.tex) | Matched copies and a selected six-probe coincidence | 20 |
| [Four](../papers/I/Four.tex) | How many coordinates identify a calibrated response distance? | 29 |
| [Alphabet](../papers/I/Alphabet.tex) | How many settings does a recurrent experiment need? | 21 |
| [Nine](../papers/I/Nine.tex) | Nine settings suffice and eight fail on a trained recurrent benchmark | 28 |

## Collection II

30 files · 529 pages

### Graphs and the information in a measurement

| Source | Title | Pages |
| --- | --- | ---: |
| [Eleven](../papers/II/Eleven.tex) | Two diamonds, eleven vertices and the first transverse Ising distinction | 16 |
| [Laws](../papers/II/Laws.tex) | What all the answer histograms can hide | 24 |
| [Dimension](../papers/II/Dimension.tex) | How many independent probabilities can a graph experiment measure? | 20 |
| [Blind](../papers/II/Blind.tex) | Matched spin statistics and incompatible optimal orders at distance one | 32 |
| [Orders](../papers/II/Orders.tex) | Recognizing edge-isoperimetric orders on regular graphs | 19 |
| [Compatibility](../papers/II/Compatibility.tex) | Programming the compatibility of optimal cardinalities | 11 |
| [Linear](../papers/II/Linear.tex) | Linear obstructions to nesting in regular graphs | 20 |

### Costs, timing and representation

| Source | Title | Pages |
| --- | --- | ---: |
| [Circuit](../papers/II/Circuit.tex) | Boolean constraints as incremental coverage | 13 |
| [Flags](../papers/II/Flags.tex) | When every incomplete record agrees | 12 |
| [Thresholds](../papers/II/Thresholds.tex) | How rank changes the shortest experiment | 26 |
| [Horizon](../papers/II/Horizon.tex) | The two ends of a perfect order. A sharp second-order cost at the rank threshold | 26 |
| [Extras](../papers/II/Extras.tex) | Ten extra tests at the rank threshold | 13 |
| [Parity](../papers/II/Parity.tex) | The case cost of hiding a perfect order | 21 |
| [Scales](../papers/II/Scales.tex) | The cost of hiding a large loss at an unknown budget | 21 |
| [Stopper](../papers/II/Stopper.tex) | The value of randomizing a test order | 12 |

### Intervals and signed arrays

| Source | Title | Pages |
| --- | --- | ---: |
| [Intervals](../papers/II/Intervals.tex) | What interval experiments reveal from a few rows or a few columns | 12 |
| [Fifth](../papers/II/Fifth.tex) | Five-row differences invisible to triples in a two-interval experiment | 12 |
| [Strips](../papers/II/Strips.tex) | When can a rank-one change hide a different covering number on a line? | 21 |
| [Restriction](../papers/II/Restriction.tex) | A restriction theorem for sparse signed arrays | 15 |
| [Support](../papers/II/Support.tex) | Small signed arrays with vanishing marginals | 11 |

### Recurrent constructions and calibration

| Source | Title | Pages |
| --- | --- | ---: |
| [Dials](../papers/II/Dials.tex) | When a bit of precision saves a setting | 13 |
| [Networks](../papers/II/Networks.tex) | Minimum recurrent width for interval menus and the price of adding the writes | 20 |
| [Edits](../papers/II/Edits.tex) | Editing in pairs and in groups | 15 |
| [Probe](../papers/II/Probe.tex) | Six labels and one off-center probe | 14 |
| [Calibration](../papers/II/Calibration.tex) | Four efficient trajectories for ten real-valued settings | 19 |
| [Pooled](../papers/II/Pooled.tex) | Fifteen real settings suffice and fourteen cannot work | 17 |

### Representations of integers

| Source | Title | Pages |
| --- | --- | ---: |
| [Sums](../papers/II/Sums.tex) | How much can a sum force about its summands? | 20 |
| [Alternating](../papers/II/Alternating.tex) | Changing the required label in all representations of a sum | 20 |
| [Boundary](../papers/II/Boundary.tex) | How a near-maximal observation budget restores the two-ended cost | 24 |

### Research notes and priority

| Source | Title | Pages |
| --- | --- | ---: |
| [Sources](../papers/II/Sources.tex) | What transfers to finite experiments? Sources and priority risks | 10 |

[Contribution guide](../CONTRIBUTING.md) · [Back to the overview](../README.md)
