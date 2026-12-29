# Equal ranks, different missing information

**Geometry of Distinguishability · v0.1.2 · 29 December 2026**

[Illustrated update](Review.pdf) · [Reproduction guide](../checks/review/README.md) · [Seven-vertex question](CHALLENGES.md) · [Scope of the collection](EVIDENCE.md)

Two graph experiments each fall nine dimensions short of recovering a population. For one experiment, even all 36 single nested questions together cannot restore what it missed. For the other, just two extra questions suffice. The number of missing dimensions alone does not tell us how to recover them.

A separate test concerns a recurrent network. A menu of 15 settings fitted to 480 networks can fail on a new network, even when a continuous dial succeeds with two simple settings. The original benchmark and the new transfer test use different networks.

## The small collision

Choose A or B. Toss a fair coin for the graph within that population, then label its seven vertices uniformly at random.

![A1, A2, B1 and B2. Vertices 5 and 6 in B1 share both neighbors.](twins.svg)

All four graphs have nine edges and the same degrees in sorted order. In B1, vertices 5 and 6 have exactly the same two neighbors, 0 and 1. None of the other three graphs contains such a pair. The chance of seeing this property is zero under A and one half under B.

For design 1 below, every one of its four joint answer distributions is identical for A and B. The [counter](../checks/review/graphs/collision.py) checks all 5,040 simultaneous relabelings of each graph for each word. There are 10,080 equally weighted draws on each side. The four histograms have 33, 20, 27 and 15 occupied bins. Every difference is exactly zero. The labels in the figure encode the edge masks using bit $j(j-1)/2+i$ for $i<j$, starting at zero.

**One way to tell them apart.** Include five vertices and mark two of the five. Count edges from the marked vertices to the included set, counting an edge joining the two marks twice. This is the single question `0011133`. For a score of zero, both marked vertices must see all their neighbors among the two omitted vertices. All degrees are at least two, so the marked vertices must be the twins. The only way this happens is to draw B1, omit 0 and 1, and mark 5 and 6. The probability is $1/(2\cdot21\cdot10)=1/420$ under B and zero under A. Of all 36 single nested questions, only this shape and `0011333` distinguish these mixtures.

Use [design.html](../design.html) offline. Select **Design 1**, then **Design 1 + twin test**. The last row reports the largest gap anywhere in the histogram and total variation across all bins. The probability $1/420$ refers only to the zero bin.

## What the missing directions hide

A [word](CHALLENGES.md#enter-a-design) fixes two questions asked on the same draw. The four words give separate joint distributions. Each graph type is one column in the stacked count matrix. Recovering an arbitrary mixture requires all 1,044 columns to be independent.

| Design | Four words | Exact rank | Best one extra single | All singles |
| --- | --- | ---: | ---: | ---: |
| 1 | `17ccfff 337ddff 377cdff 37dddff` | 1,035 | 1,037 | 1,038 |
| 2 | `337cdff 337dfff 377cdff 377ddff` | 1,035 | 1,043 | 1,044 |

These are improvements on the rank-1,034 prefix in the [five-pair example](CHALLENGES.md). No optimality claim is made for 1,035.

**How to check the rank.** The 21 possible edges give 522 pairs of complementary graph types. Complementing reverses the two score axes of each joint histogram. Sums and differences of paired columns therefore have disjoint images over the rationals. For each design, rank modulo 65,521 gives lower bounds of 518 on the sums and 517 on the differences. The [integer certificate](../checks/review/graphs/rank-certificate.json) supplies four and five independent kernel vectors respectively. The [checker](../checks/review/graphs/verify_ranks.py) verifies zero products with arbitrary-size integers and an independence minor in each basis. The lower and upper bounds agree.

**How to check the additions.** For a single nested law only the two set sizes matter. With $0\le n\le m\le7$ there are 36 choices including constant questions. Encode each as $7-m$ zeros, $m-n$ ones and $n$ threes. If $K$ is a basis matrix for the kernel of the original four-pair matrix $M$, appending rows $S$ increases the rank by exactly $\operatorname{rank}(SK)$. This follows by restricting $S$ to the old kernel. [Integer elimination on the projections](../checks/review/graphs/single.py) checks every individual addition. [GMP elimination](../checks/review/graphs/ranks.py) checks the full stacks for the reported ranks from independently generated count tables.

- In design 1, `0011133` and `0011333` tie for best single addition. Even stacking all single laws leaves six dimensions unresolved.
- In design 2, `0111333` is the unique best single addition. Along with `0011133` it gives full rank. The two extra questions can be asked on separate draws. Exactly two additional single laws are necessary and sufficient **for this fixed design**.

These extra observations are outside the rules of [NestedFour](../Challenge.lean#L89-L98). The challenge remains open.

## What the search excludes

There are 6,435 sorted words over the nested alphabet and 3,312 after swapping the questions. A full solution must have rank 522 in its difference columns. The [sweep](../checks/review/graphs/nested_four_sweep.cpp) searches only that part.

| Prime | Target | First choices | Pairs | Triples | Final trials | Highest seen | At target |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [1,000,003](../checks/review/graphs/1000003.txt) | 522 | 77 | 1,037 | 1,510 | 22,255 | 517 | 0 |
| [1,299,709](../checks/review/graphs/1299709.txt) | 518 | 78 | 1,161 | 2,528 | 46,463 | 517 | 0 |

Within any proposed quartet choose the block of largest rank, then repeatedly take the remaining block of largest rank gain. Enlarging the existing span can only decrease the gain from a particular block. For successive gains $a,b,c,d$, the total rank is at most each of $4a$, $a+3b$ and $a+b+2c$. The search tests these bounds and evaluates surviving fourth choices on the kernel of the prefix. Ties can repeat quartets. Final trials count the surviving branches.

The first run excludes 522 in its field. Its cutoff says nothing definitive about 518 through 521. The second excludes 518 and above in its field. In both fields a tested design attains 517. The [positive controls](../checks/review/graphs/controls.txt) give full rank for the published unrestricted four-pair and nested five-pair designs at another prime.

A nonzero rational minor can vanish modulo both primes. A proof over the rationals must also justify all pruning steps over the rationals, or find an independent obstruction. Rechecking only the final trials would miss this issue.

## What transferred to new networks

The [original report](../papers/II/Pooled.tex) concerns 480 particular networks. We froze the reported settings and used the same training recipe for 288 other networks. In the new test, two copies of each network receive different initial cues. The experimenter may overwrite up to two hidden coordinates with shared values and select a challenge sign. Detection requires opposite signs on the final choice outputs, with both magnitudes at least 0.1. An opportunity is a case where the continuous dial beats the endpoints on the minimum edit count. A miss occurs when a specified menu cannot match that lower cost.

| Menu | Split 0 misses | Split 1 misses | Total of 173 |
| --- | ---: | ---: | ---: |
| Endpoints only | 90 | 83 | 173 |
| Nine fitted | 41 | 33 | 74 |
| Nine uniform | 44 | 34 | 78 |
| Twelve fitted | 22 | 17 | 39 |
| Fifteen fitted | 25 | 21 | 46 |
| Fifteen uniform | 27 | 20 | 47 |
| 174 uniform | 2 | 0 | 2 |

**Counting cases.** The review supplied seeds and aggregate counts, with a stated denominator of 184,320. The reconstruction matching every count uses 288 networks × 2 splits × 320 histories = 184,320 network–history combinations. Each has two tag signs, giving **368,640 tagged cases** under the paper's convention. A preliminary one-split reconstruction with two separate generators for the changing streams yielded 92 gains in 184,320 tagged cases. We retain this [alternative calculation](../checks/review/transfer/alternate.txt) to make the protocol distinction reproducible. The review did not supply its per-case records.

**How often did it matter?** We found 173 gains across 47 networks. Ten took one edit and 163 took two. The fitted 15 missed 46 gains on 14 networks. That is 26.6% of the observed gains, about 0.0125% of all tagged cases. The discovery screen used binary64 states. All 173 selected cases were replayed with a 448-bit recurrence. The screen could have overlooked other opportunities. This is a detection experiment only.

**Why the headline ranking is unstable.** One network, seed 31122692, contributed 22 of the 46 misses. Leaving it out changes the fitted 12 versus fitted 15 comparison from 39 versus 46 to 30 versus 24 in 146 opportunities. All networks remain in the headline table. The fitted and uniform 15-setting lists missed 46 and 47 respectively, but only 16 misses were shared. Neither comparison establishes a general ranking.

## A failure that stands on its own

For seed 31122616 on split 0, bank 1, index 58, use tag −1 and challenge −1. Overwrite coordinates 1 and 23, counted from zero, with **−1 and 19/27** respectively in both copies. This action gives a detection margin of at least 0.100979498. No single real edit works. A [standard-library checker](../checks/review/case/verify_case.py) covers every menu action at costs zero through two, with both challenges and both output orientations.

| Menu | Actions covered | Upper bound on margin |
| --- | ---: | ---: |
| Nine fitted | 80,930 | 0.094718676634 |
| Twelve fitted | 143,618 | 0.094824633628 |
| Fifteen fitted | 224,162 | 0.099359100890 |
| 174 uniform | 30,044,930 | 0.099899651232 |

The checker uses the [frozen weights and input](../checks/review/case/case.json), integer interval bounds and correctly rounded decimal exponentials. This case is sufficient to rule out universal transfer of the **specified** menu. A different 15-value menu could include both witness values. No new lower bound of 16 follows. The original finite optimum is unaffected.

## Credit and scope

Michael Jorgensen directed the project. Claude Opus proposed the two designs, supplied the modular search and reported the transfer counts in a review of [v0.1.1](https://github.com/jorgy72/geometry-of-distinguishability/releases/tag/v0.1.1). Codex reconstructed the experiments, checked the ranks, built the small collision, compared extra single laws, and prepared the independent network witness and this release. These are computational results. The 266 named Lean statements are unchanged. The review did not establish priority, audit every manuscript or formally verify these additions.

[Run the checks](../checks/review/README.md) · [All manuscripts](PAPERS.md) · [Overview](../README.md)
