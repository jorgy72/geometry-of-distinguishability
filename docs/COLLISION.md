# Four pairs miss the difference between a population and its complement

[Try the design](../design.html) · [Read the rules](CHALLENGES.md) · [Graph masks and weights](../checks/examples/complement.json)

Take a seven-vertex graph from population A. Flip every edge into a nonedge and every nonedge into an edge. This makes population B. The two populations have **no graph type in common**. If you could see the full graph, you could always say which population supplied it.

Now use the first four pairs of our five-pair design. Each pair gives exactly the same joint distribution on A and B. Even if you also know the distribution of the total edge count as a **separate observation**, you still cannot distinguish them. We make no assertion about receiving the edge count jointly with the two answers.

| Pair of questions | Assignments | Outcomes whose probabilities differ | Total variation |
| --- | ---: | ---: | ---: |
| `37dddff` | 420 | 0 | 0 |
| `337ddff` | 630 | 0 | 0 |
| `337cdff` | 1,260 | 0 | 0 |
| `357cfff` | 840 | 0 | 0 |
| `347cdff` | 2,520 | 160 | ≈ 0.00690640528 |

The fifth pair separates the populations. Its largest individual probability difference occurs at scores $(6,11)$, with probabilities about 2.133% and 2.194%. Another difference is easy to describe. A graph has no triangle about 2.335% of the time under A and 1.761% under B.

For finite laws $p,q$, total variation is $\frac{1}{2}\sum_x |p(x)-q(x)|$. The original distributions on graph types have total variation one. Each of the first four measured laws has total variation zero. This is an exact failure of this particular design. It leaves the [four-pair problem](CHALLENGES.md) open.

## Verify directly

Run the [standard-library counter](../checks/collision.py) with Python 3.10 or newer.

```sh
python3 checks/collision.py
python3 checks/collision.py 37bcdff fffffff
```

The second command also checks two extra words. The first of them separates the populations. The second counts every edge twice in both questions and fails. A question that separates this example can still fail on a different population.

Each [record](../checks/examples/complement.json) gives a mask $g$ and a positive integer weight $w$ for A. The number is stored as a decimal string so no parser rounds it. For $0\le i<j\le6$, bit $j(j-1)/2+i$ represents the edge $\{i,j\}$. B gives the same weight to $(2^{21}-1)-g$. Divide by the sum of the weights to get probabilities, then randomly relabel the graph.

The counter checks the following facts using integer arithmetic.

1. The 307 masks are distinct minima of their relabeling orbits. The minimum of a complemented orbit is the full mask minus the original orbit's maximum. None of those 307 new minima occurs in the original list.
2. The total weights at each edge count match. The weights of triangle-free graphs differ.
3. For each word, all distinct assignments of its digits are equiprobable. The counter uses two oriented edge masks per question, so an edge in the intersection counts twice. It adds integer weights separately for the original and complemented graphs and compares every bin. Decimal conversion is only for display.

The [offline checker](../design.html) performs a second calculation. It reconstructs the two populations in the full list of 1,044 types and uses counts of induced edges to obtain each answer. It compares ticket totals with arbitrary-precision integers, independently of the modular rank calculation.

## Reconstruct the example

After [setting up NumPy, C++ and GMP](../verification/README.md#run-the-finite-checks), run the [generator](../checks/code/complement.py). The first command compares the result to the stored file. The second generates the JSON without reading the stored weights.

```sh
python3 checks/code/complement.py
python3 checks/code/complement.py --emit > regenerated.json
```

Here is the construction. Complementation partitions the 1,044 types into 522 pairs. There is no fixed type because 21 possible edges cannot split evenly. Orient each pair $(g,h)$ by increasing canonical mask. If $M_g$ is the column of the four joint laws for $g$, form a matrix with columns $M_g-M_h$. Within each word we use counts, since the denominator is constant across graph types.

| Constraints imposed in order | Exact rank | Remaining dimension |
| --- | ---: | ---: |
| The four joint laws | 516 | 6 |
| Also equal edge-count histograms | 517 | 5 |
| Also zero weights at four selected pairs | 521 | 1 |

For the second step, add rows $1_{|E(g)|=e}-1_{|E(h)|=e}$ for $0\le e\le10$. The other edge counts give their negatives. To choose one reproducible example in the five-dimensional space, set the coordinates of the pairs containing masks `36208`, `39585`, `102176` and `104096` to zero. Those choices serve only to select a line. The [exact elimination code](../checks/code/law_ranks.cpp) computes the ranks over the rationals and solves the last system by back substitution.

Clear the denominators and take the primitive integer vector $x$ on that line. Order coordinates by the smaller mask and take the sign with first nonzero entry negative. If $x_i>0$, give $g_i$ weight $x_i$ in A. If $x_i<0$, give $h_i$ weight $-x_i$ in A. Reverse these choices for B. The observed differences are exactly the matrix times $x$, hence zero. The separate counter above can check that conclusion directly without using the rank computation.

This finite example was constructed while packaging the research. Its verification is computational. It is outside the [Lean theorem inventory](THEOREMS.md).

[Back to the challenge](CHALLENGES.md) · [What is established](EVIDENCE.md) · [Overview](../README.md)
