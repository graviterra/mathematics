# Exact checks and scope

**Graviterra** · Independent composition

[Overview](README.md)

The notes give written proofs. See the [separate Lean replay](lean/README.md) for the finite classification, cover product, transpose equivalence and finite premise upper bounds. The following focused calculations were run separately as checks. The descriptions specify the input, arithmetic and test so the calculations can be repeated without a Lean build. No finite calculation certifies the universal statements.

## Tensor membership and labelled ranks

Enumerate the subspaces of $\mathbb F_2^3$ by taking the spans of all ordered triples of vectors, including zero, and deduplicating. There are 16. Take all $\binom{16}3=560$ unordered triples of distinct subspaces. At each degree $n=1,2,3$, for every one of the 16 test spaces $C$, generate every tensor word on a basis of $C$ and similarly for the three alternatives. Compute ranks by binary elimination. Test whether appending the candidate words to the alternatives increases rank, and independently test containment in each single alternative by set inclusion.

| Degree | Comparisons | Tensor inclusion with no individual containment |
|---|---:|---:|
| 1 | 8,960 | 3,388 |
| 2 | 8,960 | 252 |
| 3 | 8,960 | 0 |

There were no failures of the converse. For each triple compute $D_n$ by adding the single ranks, subtracting the pair ranks, then adding the triple rank. Set $D_0=1$. The [Hankel decoder](RANKS.md#4-what-the-rank-data-determine) for triples gives $D_1$ when $D_2=D_1^2$, and otherwise
$$
 \frac{D_3-D_1 D_2}{2(D_2-D_1^2)}.
$$
Compute the fraction over the rationals. All 560 answers agreed with the dimension of the set intersection.

## Fixed-type filtration bound

Use the [two size-three families](FILTRATIONS.md#3-fixed-weights-and-a-sharp-finite-bound) over $\mathbb F_3$ in the basis $q,z,e$. Both include the flag with $q,e,z$ at weights $2,1,0$. Complete each family by flags with $e,tq+z,q$ at weights $2,1,0$, using $t\in\{0,1\}$ and $t\in\{0,2\}$ respectively. Generate the weighted tensor words at each degree and insert them in decreasing weight order into three elimination tables modulo three, for the two families and their union. Equality of both ranks with the union rank checks equality of the actual subspaces.

Every cut agreed through degree four. In degree five exactly the following cuts differed, where each listed level represents the cut from the preceding integer, exclusive, through the given integer, inclusive.

| Level | First rank | Second rank | Union rank |
|---|---:|---:|---:|
| 8 | 52 | 52 | 62 |
| 7 | 112 | 112 | 122 |
| 6 | 182 | 182 | 187 |
| 5 | 229 | 229 | 230 |

In particular, just comparing the two dimensions would have missed every difference.

## Nodal cubic

For order $k$ and degree $n$ form the rational matrix with columns indexed by $X^aY^bZ^c$, $a+b+c=n$, and rows indexed by $i=2,\ldots,10$ and $l,r\ge0$ with $l+r<k$. The entries are the coefficients of $y^lz^r$ in
$$
 i^a(i^2+y)^b(1+i^3+z)^c.
$$
This imposes the local multiplicities in [the interpolation proof](DELAY.md#the-interpolation-calculation). Add the evaluation row at $(1,1,2)$ and see whether the rank rises, by exact rational reduction.

| $k$ | Kernel dimension at $3k$ | At $3k+1$ | Evaluation increases rank |
|---|---:|---:|---|
| 1 | 1 | 6 | Only at $3k+1$ |
| 2 | 1 | 9 | Only at $3k+1$ |
| 3 | 1 | 12 | Only at $3k+1$ |
| 4 | 1 | 15 | Only at $3k+1$ |

Separately, exact rational comparison using the proved formula for $M(n)$ returned first disagreement $3j+1$ for $1\le j\le100$. That last check concerns the rounding and strict inequality alone.

## Integer lattices

For each $N=2,\ldots,80$ enumerate pairs $(k,l)$ by increasing total $n=1,\ldots,N$ and compare $k+(N-2)l$ with $\min((2N-2)l,2k)$. In each of the 79 cases the first strict decrease occurred at $n=N$, as in [the diagonal calculation](ARITHMETIC.md#two-losses-and-a-delay).

## Closure classification and copy costs

**Four labelled points.** Enumerate the $2^{14}$ set systems containing the empty set and the full four-point set. Keep those closed under pairwise intersection. There were 2,271 closure systems. For each set $A$ compute its closure by intersecting closed supersets. For each closed $D$, intersect all subsets with closure $D$ and test whether that intersection generates $D$. This agreed with the anti-exchange check in all 2,271 systems. Precisely 485 satisfied both properties.

For each of the 485 geometries retain all permutations whose prefixes are closed. Score each point by five to its position in each retained permutation, counting from zero. Compare the resulting one-slot closure with the original closure on every subset and candidate. All 31,040 comparisons agreed. For every generated point outside the input subset, in each coordinate the sum over the subset was at least its cardinality times the candidate score. This checks the common-average certificate in the [finite representation](THEOREM.md#2-the-finite-classification).

**Plane slopes.** For all 2,203 coprime pairs $1\le p,q\le60$, enumerate positive counts $(a,b)$ in increasing total cost. Record the first costs at which $aq-bp$ is zero, positive and negative. In every case these were $p+q$, $\lfloor p/q\rfloor+2$ and $\lfloor q/p\rfloor+2$ respectively. This tests the [facet and vertex formulas](BOUNDS.md#3-all-three-regimes-in-a-plane) with exact integers.

## Earlier formal work

The local digests of [TensorWindow.lean](../gaussian-noise/TetraStereo/Gaussian/TensorWindow.lean) and [TensorCost.lean](../gaussian-noise/TetraStereo/Gaussian/TensorCost.lean) matched the corresponding entries in the [source manifest](../gaussian-noise/evidence/sources.sha256). The existing [extension replay log](../gaussian-noise/evidence/extension/driver.log) records their verification. The earlier results use the explicit inclusions of the [two-factor window](../gaussian-noise/RIGIDITY.md). That earlier Gaussian package was not rebuilt here. The [new replays](lean/README.md) concern an isolated set of seventeen modules on convex geometries.

## Further convex geometry checks

The [standalone verifier](checks/README.md) adds tests of the product, transposition, changes at finite budgets and the path-count construction. Its recorded output is in [run.log](checks/run.log).

The [score generator](checks/construct.py) also checks 82 small integer designs and the five-label example in the [paper](paper/README.md). The [six-probe certificate](checks/six-probes.json) records each of the 53 deletions individually. See [how to repeat the calculations](checks/README.md).

The [first-win table](checks/six-probes-ten.json) provides all 58 deletion witnesses together with every winning count vector of cost eleven. [Two integer searches](FOUR-PROBES.md#3-two-finite-exclusions-at-five-and-six-copies) independently exclude thirteen rivals with four probes at budgets five and six. The [rank replay](lean/evidence/rank.log) is separate from these computations.

The [four-probe grid analysis](FOUR-SPECTRUM.md) extends the upper bounds through budget eleven. The [smooth-vertex analysis](SMOOTH-FOUR.md) is conditional on the four edge directions at the top forming a lattice basis. [Parity descent](DESCENT.md), the [four-dimensional instance](lean/TetraStereo/Replication/Fourteen.lean), the [all-dimension construction](CEILING.md) and the [rank tradeoff](FRONTIER.md) have different verification scopes. The first two have kernel-checked components. The latter two use written proofs and exact calculations in the [integer checks](checks/README.md). The new [certificate](CERTIFICATES.md) and [bounded-family](DECODER.md) theorems are written proofs.
