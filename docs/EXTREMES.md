# Identical answers can conceal opposite decisions

**Computer-assisted result for review.** This note records the later nine- and ten-vertex certificates. The accompanying [Laws manuscript](../papers/II/Laws.tex) develops the observation model and the smaller cases. The new thresholds below use a mathematical argument plus exact finite checks. They have no Lean proof in this release.

## What the observer knows

A box contains graph tickets. Draw one ticket, uniformly permute its vertices and report

$$
 B(P,Q)=\sum_{i\in P}\sum_{j\in Q} A_{ij}
$$

for the adjacency matrix $A$ of the selected simple graph. Inside the intersection, edges count twice. The observer knows the **separate distribution** for every fixed choice of $P,Q$. Queries can overlap or be equal. Their responses on the same draw are unavailable.

An order is *perfect* here if every prefix induces as many edges as any set of its size. This is the edge-isoperimetric ordering problem. It is unrelated to the perfect graph property. Ask how far apart the two boxes can be in the probability that the drawn graph admits such an order.

| Constraint | First size where one box always succeeds and the other always fails | Witness |
| --- | ---: | --- |
| Edge count allowed to vary | **9** | 964 weighted graph masks, 8 through 24 edges |
| One common edge count for every ticket | **10** | 777 weighted masks, all with 24 edges |

On nine vertices, asking $P=Q=V$ already gives the distribution of twice the edge count. The example therefore matches that marginal. Revealing the edge count **together with** every other answer is a stronger experiment.

## Verify existence

A graph is the integer whose bit $j(j-1)/2+i$ indicates edge $\{i,j\}$ for $0\le i<j<n$. Each compressed JSON file contains pairs `[mask, signed_weight]`. Negative weights belong to the perfect box. Positive weights belong to the other. Take absolute values within each box and normalize by its total. The totals agree.

- [Nine vertices](../checks/evidence/nine_extreme.json.xz) use 454 masks on the perfect side and 510 on the failing side.
- [Ten vertices](../checks/evidence/ten_joint.json.xz) use 382 and 395. These masks have unequal weights. The number of masks is not the probability mass.

For each mask, [the checker](../checks/code/check_extreme.cpp) computes every induced edge count $e(S)$ by deleting a vertex and adding back its incident edges in the set. It finds all size-wise maxima. Starting at the full set, it traverses only deletions that land on a maximum at the next size. It reaches the empty set precisely when a perfect order exists.

For the response it uses

$$
 B(P,Q)=e(P\cup Q)+e(P\cap Q)-e(P\setminus Q)-e(Q\setminus P).
$$

Classify a question by the sizes of the first-only, second-only and common parts. Under uniform relabeling, each allocation of a given shape occurs equally often. Symmetry allows exchanging the two sets. For every shape and every possible score, the signed weighted sum of allocation counts must vanish. The program checks all 2,435 bins at nine vertices and all 3,871 at ten with arbitrary-precision integers. The denominators are constant within each shape. Normalizing therefore gives identical distributions.

## Verify minimality

The eight-vertex [separator](../checks/evidence/eight_separator.json) assigns a coefficient to each retained histogram bin. For every graph the resulting linear combination is strictly negative on the perfect side and strictly positive on the failing side. Equal observation laws force equal averages of this statistic. Boxes supported entirely on opposite sides are therefore impossible.

At nine vertices the [second certificate](../checks/evidence/nine_fixed.json) may choose a different separator for each edge count. That is sufficient when the count is fixed and known. In strata with only perfect graphs the conclusion is immediate. Using different separators across strata would require information missing from the varying-edge model.

The [enumerator](../checks/code/wide_laws.cpp) builds graphs by adjoining a vertex of minimum degree in the new graph. Removing any minimum-degree vertex takes a graph to one of the previous representatives. Trying all neighborhoods of that representative therefore recovers its isomorphism class. Sorting by degree and minimizing the mask over permutations within equal-degree cells gives a canonical representative.

- [Eight vertices](../checks/code/eight_check.py) give 12,346 types, 151 without a perfect order. A second implementation recomputes the columns, while Burnside counting checks the census size.
- [Nine vertices](../checks/code/nine_check.cpp) give 274,668 types, 6,139 without a perfect order. All 274,668 histogram fingerprints in the run were distinct. The program also checks order counts via a second recurrence and verifies the integer sign inequalities directly. Distinct fingerprints alone would be insufficient for this last step.

**Why this excludes every smaller size.** Add isolated vertices until the desired size is reached, then relabel uniformly. Conditional on the positions of the original vertices, any query on the enlarged graph restricts to a fixed query on the old graph. The separate laws still agree. A perfect order extends by appending isolates. Conversely, remove the added isolates from a perfect order. At the instant the $k$th original vertex is reached, the prefix contains a $k$-set of original vertices and some isolates. Any better original $k$-set with those same isolates would contradict prefix optimality. Thus success and failure both persist. Adding isolates also preserves a common edge count.

## What still separates the ten-vertex boxes?

The ten-vertex witness matches two additional observations, each supplied separately from the query answers.

1. The joint distribution of the maximum-edge curve and the sorted vertex degrees.
2. The distribution of the unlabeled graph induced on a uniformly sampled six-set.

The distributions of the numbers of maximizing sets differ. So do the seven-vertex induced distributions. The [deck check](../checks/code/deck_verify.py) counts all of these controls.

Now allow two induced edge counts on a **common labeled draw**. Under the direct cost $|S\cup T|$, no distinction is possible with at most six labels, because the sampled six-vertex distributions coincide. Disjoint sets of sizes three and four already distinguish the boxes. With access to all ten labels and equal prior odds, optimal classification success is about 50.234% for a fixed pair and 50.296% for an adaptive pair.

For a fixed first set, relabelings preserving it make only the size and overlap of the second set relevant. [The counter](../checks/code/two_induced.cpp) tabulates every joint outcome. [The optimizer](../checks/code/two_bayes.py) sums positive probability differences to obtain total variation, then converts it to success by $(1+\mathrm{TV})/2$. Adaptivity permits the second shape to depend on the first score. The [stored exact fractions](../checks/evidence/twojoint.json.xz) are compared to a fresh calculation. Different encodings can give different label costs.

A full gap in existence of the order can coexist with a tiny advantage in guessing the box from two answers. This is a statement about specified observations of finite populations.

## Run the checks

Use the [dependency instructions](../verification/README.md). The first command verifies the two witnesses, their additional observations and the two-query game. The second adds the smaller-size exclusions.

```sh
python3 checks/extremes.py
python3 checks/extremes.py --full
```

[Open problem](CHALLENGES.md) · [Scope and limits](EVIDENCE.md) · [Overview](../README.md)
