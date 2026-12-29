# Can four nested pairs recover a graph population?

[Statement in Lean](../Challenge.lean#L49-L98) · [Design checker](../checks/code/design.py) · [Derivation in Laws](../papers/II/Laws.tex#L405-L477)

**Open in this project.** Give four valid words whose combined matrix has rank 1,044 over the rationals, or prove that every such four-word matrix has smaller rank. An earlier result settling either direction would also help.

## Rules of the experiment

1. Nature chooses a simple undirected graph on seven vertices from an unknown distribution, then relabels it uniformly. There are 1,044 isomorphism types. Recovering the population means finding the probability of each type.
2. One question specifies two vertex sets $P,Q$. It returns the sum of entries of the adjacency matrix over $P\times Q$. Thus an edge with both ends in $P\cap Q$ counts twice. Call the question **nested** if $P\subseteq Q$ or $Q\subseteq P$. Equality and empty sets are allowed.
3. A pair consists of two questions on **the same labeled draw**. You get their exact joint distribution. All pairs are fixed in advance. You get no information linking answers across different pairs and no extra observations.
4. Nesting is required *inside each question*. The two questions of a pair can be unrelated.

The underlying population is fixed. The graph type may change from one draw to the next. This differs from reconstructing one fixed graph and from drawing twice independently for the two answers. Sampling error is outside this question.

## Check a design in a browser

Download [design.html](../design.html) and open it with JavaScript enabled. Start from **Four nested**, change a word and select **Check rank**. The page works offline with up to five words. Compare against [two populations related by complementation](COLLISION.md) or the [two-type mixtures](REVIEW.md#the-small-collision). The comparison buttons switch between examples without rerunning elimination.

The [browser code](../web/rank.js) checks that the graph representatives are minimal under all relabelings and that their orbit sizes sum to $2^{21}$. It counts scores from induced subgraphs and uses the prime 65,521. Each coordinate in the elimination workspace stays below $5040+1044(65521-1)^2 < 2^{53}$, so the integer arithmetic fits exactly. Use the separate Python checker for another scoring implementation, another prime or exact rational elimination.

## Enter a design

For each vertex record one hexadecimal digit. From least to most significant bit its memberships are $P_1,Q_1,P_2,Q_2$. The seven digits form a word. The digit `3` means membership in both sets of question one and neither set of question two. The digit `b` adds membership in $Q_2$. The labels can be permuted independently in each word.

Since each score is symmetric in its sets, you may orient each nested question with the larger set first. This leaves the alphabet `013457cdf`. The checker handles either orientation. Install NumPy as described in the [verification guide](../verification/README.md).

```sh
# Four unrestricted pairs, with seven of the eight questions nested
python3 checks/code/design.py --require-full

# Five nested pairs
python3 checks/code/design.py --nested --require-full

# A genuine failure. Remove the last of those five.
python3 checks/code/design.py --nested --exact 37dddff 337ddff 337cdff 357cfff
```

Replace the four words in the last command with your own. Omit `--exact` for a fast one-prime test. With `--require-full`, an unsuccessful certificate returns a nonzero exit status.

| Fixed design | Cumulative ranks modulo 1,000,003 |
| --- | --- |
| `337dfff 37bcdff 377cdff 37dddff` | 381, 671, 883, **1,044** |
| `37dddff 337ddff 337cdff 357cfff 347cdff` | 374, 651, 867, 1,034, **1,044** |

The word `37bcdff` in the first row has an incomparable set pair in its second question. In the second row, the first four words alone give a 1,555 by 1,044 matrix. Integer elimination gives exact rank 1,034 and nullity 10. That failure rules out just this selection.

[An explicit collision](COLLISION.md) shows what those missing dimensions mean. Two disjoint populations, each on 307 graph types, have identical laws for these four pairs. Try the offline checker to see whether your design can separate them. Separating this example is necessary for a solution and leaves the full rank check to do.

## What the review added

| Four nested pairs | Exact rank | With the best extra single law | With all 36 single laws |
| --- | ---: | ---: | ---: |
| `17ccfff 337ddff 377cdff 37dddff` | 1,035 | 1,037 | 1,038 |
| `337cdff 337dfff 377cdff 377ddff` | 1,035 | 1,043 | 1,044 |

These are two specific failures. We do not know the maximum rank among all four-pair designs. For design 2, two extra single laws already suffice. See [the projection argument](REVIEW.md#what-the-missing-directions-hide) and the [integer certificates](../checks/review/graphs/rank-certificate.json).

For the global question, pair each graph type with its complement. Since 21 is odd, no type equals its complement. Replace each pair of columns by their difference and sum. Full rank requires 522 independent difference columns. Two [modular searches](../checks/review/graphs/nested_four_sweep.cpp) reduced 6,435 sorted nested words to 3,312 by exchanging the two questions. One run excluded difference rank 522 modulo 1,000,003. The second excluded ranks 518 through 522 modulo 1,299,709. The [search record](REVIEW.md#what-the-search-excludes) explains the pruning and the rational gap.

A route to a negative answer would certify each pruning bound and each surviving quartet over the rationals. Simply changing the arithmetic on the final trials would leave the discarded branches unchecked.

## Why the test decides recovery

Build a matrix with one column per graph type. For each word, run through all distinct assignments of its digits to the vertices. Each ordered score pair contributes a row giving its frequency in each column. Uniform relabeling makes these assignments equiprobable, even for graphs with symmetries. The assignment count depends on the word alone. Dividing its block of rows by that count preserves rank.

The matrix sends the vector of population weights to the observed histograms, up to those known row factors. Full column rank gives uniqueness. A nonzero minor modulo a prime certifies a nonzero integer minor. **A smaller modular rank is inconclusive.** It may indicate a prime dividing the relevant minors. The optional `--exact` path performs integer row operations and removes common factors using GMP.

If the rational rank drops, choose a nonzero rational vector in the kernel and clear denominators. Each block has a constant positive column sum, so the vector sums to zero. Its positive and negative parts give two different populations of equal total weight with identical observations. This also proves that testing rational distributions suffices even when the unknown weights are real.

[`Seven.Recovers`](../Challenge.lean#L89-L97) uses equal-length lists of tickets. To realize one integer unit assigned to a graph type, include all $7!$ relabelings of one representative, **with repetitions**. This gives every unit the same total mass regardless of automorphism group. Conversely any exchangeable finite list assigns rational mass to graph types. This bridge is an argument on paper. The Lean file defines the proposition and leaves its truth value open.

## Why the lower bound is four

Restrict the population to the 882 graph types with 7 through 14 edges. The [three-pair calculation](../checks/code/three_full.py) examines 23,730 word shapes after symmetries. For each edge, add either its pair of score contributions or zero while recording the edge count. The resulting support bounds the number of distinct rows. When the word is symmetric under swapping questions, transposed answers give identical rows.

Only eight shapes exceed the support bound of 290. Exact rational elimination on those shapes gives just one with rank greater than 290, of rank 298. Repeating a shape adds no rank. Hence three pairs together have rank at most $298+290+290=878<882$. This argument allows unrestricted questions.

## Useful contributions

- **A positive answer** can be a four-word nested design and the exact command that certified it. We can check it by a second scoring algorithm.
- **A negative answer** needs to cover every nested design. A list of unsuccessful searches or a drop modulo several primes leaves a gap.
- **An independent audit** could formalize the matrix-to-tickets argument, check the three-pair exclusion or identify the earliest equivalent formulation.

A separate question about recurrent experiments appears at the end of [Edits](../papers/II/Edits.tex#L336-L337). Can three fixed rational units handle two edits on arbitrary two-interval rows at inverse-linear tolerance? The restrictions on rows and the tolerance are part of that question.

[Contribution guide](../CONTRIBUTING.md) · [Evidence boundaries](EVIDENCE.md) · [Back to the overview](../README.md)
