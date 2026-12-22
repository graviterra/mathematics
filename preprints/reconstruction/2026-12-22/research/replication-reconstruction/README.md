# Reconstruction under independent composition

**Graviterra** · Independent composition

[**Start with the convex geometry results**](CONVEXITY.md) · [**General classification and proof**](THEOREM.md) · [Individual certificates](CERTIFICATES.md) · [Whole-family decoder](DECODER.md) · [Measurement counts](MEASUREMENTS.md) · [Adaptive discovery](DISCOVERY.md) · [When a finite prefix suffices](BOUNDS.md) · [Three regimes for flags](SPECTRA.md) · [Infinite generators](INFINITE.md) · [Cone representation](REALIZATION.md) · [Separate channels](CHANNELS.md)

**[What appears new?](PRIORITY.md)** The audit separates classical results, earlier Graviterra findings and deductions made during the comparison. Start with [the sharp cost of separating the two hulls](SEPARATION.md), [fixed-dimensional recognition](SHELLINGS.md) or [the first-win history theorem](HISTORIES.md).

With a common choice of alternative, additive test scores and a maximum over alternatives, the closures on a finite set of distinguishable profiles are exactly **convex geometries**. Each closed set has a unique irredundant generator. With pass/fail tests combined by conjunction, the answer specializes to ordinary topological closure. The results below motivated this classification.

**Which alternatives can we add without changing any observation, however many copies we take?**

This question puts a mathematical object behind the reconstruction problem. If the observation of a family is a sum, take the family of **all** candidates whose addition changes nothing. This is a closure operation. Two families have identical observations exactly when their closures agree. The work is to compute that closure, and to decide whether finitely many copies already determine it.

## One choice shared across independent slots

For a nonempty family of subspaces of a fixed vector space $V$, compare
$$
 \sum_{A\in\mathcal A} A^{\otimes n}
 \quad\text{and}\quad
 \sum_{A_1,\ldots,A_n\in\mathcal A} A_1\otimes\cdots\otimes A_n
 =\left(\sum_{A\in\mathcal A}A\right)^{\otimes n}.
$$
On the left the vectors vary independently **inside one shared alternative**. On the right even the alternative is chosen afresh. The right side can be computed from the first span alone. The left side can distinguish two families with that same span. So the experimental order matters. We need the ability to replicate before forgetting the choice.

Write $R_n$ for the left side. The decoder sends a sequence of observed subspaces $W=(W_n)$ to
$$
 D(W)=\{C\le V:C^{\otimes n}\subseteq W_n\ \text{for every }n\ge1\}.
$$
It obeys $R(\mathcal A)\le W\iff\mathcal A\subseteq D(W)$, where the left comparison is degree by degree. In particular $D R$ is a closure and $R D R=R$.

For finite families, the separating-functional proof in the question computes the closure exactly,
$$
 \boxed{\quad D R(\mathcal A)=\downarrow\mathcal A
 =\{C:\exists A\in\mathcal A,\ C\subseteq A\}.\quad}
$$
If the distinct maximal members are $A_1,\ldots,A_m$, degree $m$ alone computes this set. If no $A_i$ contains $C$, choose $x_i\in C\setminus A_i$ separately for each $i$, together with a functional killing $A_i$ but taking value one at $x_i$. The product of the functionals separates the tensor of the witnesses from the sum. This works even over a finite field where the union of the alternatives might cover every individual vector of $C$. The coordinate hyperplanes in $K^m$ show that the degree cannot be reduced in general. Every shorter basis word misses a letter.

Thus the object is the **finitely generated down-set in the subspace lattice**, uniquely specified by its maximal antichain. Union of alternatives becomes union of down-sets. The graded tensor spaces realize this order faithfully and respect tensor products up to grouping the factors. Positive degrees cannot distinguish the empty family from the singleton zero space.

[Subspaces](SUBSPACES.md) gives the algebraic formulation, the sharp comparison against competitors of unbounded size, and the extension to infinite families in finite dimension. There the recovered object is the Zariski closure of the down-set in each Grassmannian.

## The decisive choice for filtrations

A decreasing filtration records a subspace at each threshold. Retain the threshold in every slot and the same proof recovers maximal filtrations in degree $m$. Retain just the sum of thresholds and it becomes possible for several alternatives to cover a candidate together forever.

In a shared adapted basis let $w_i$ be the alternative weight vectors. A word with letter counts $c$ is visible up to level $\max_i c\cdot w_i$. The exact closure in this basis is
$$
 \operatorname{conv}\{w_1,\ldots,w_m\}-\mathbb R_{\ge0}^d.
$$
For instance $(1,1)$ is hidden by $(2,0)$ and $(0,2)$ at every degree. Indeed $k+l\le\max(2k,2l)$ for every word. Neither alternative contains the candidate at all individual thresholds.

[Filtrations](FILTRATIONS.md) proves the general form of this convexity without a common basis. Score a multilinear test by the highest level where it is nonzero. Scores add when tests are concatenated. A candidate is hidden at all degrees exactly when **one probability vector on the alternatives** makes its score at most the weighted average on every test. Convex separation turns the separate comparisons with the maximum into one simultaneous comparison. The vector certifies containment. It need not describe a physical randomization.

The number of copies required has three distinct regimes. Each observation below consists of all cuts at the indicated degrees.

| Allowed flags on a $d$-dimensional space | What a finite experiment can settle |
|---|---|
| [Same list of weights, with multiplicities](FILTRATIONS.md#3-fixed-weights-and-a-sharp-finite-bound) | For $d\ge2$ and $m$ alternatives, the single degree $1+(m-1)(d-1)$ recovers the distinct members over any field. This is sharp over sufficiently large fields. |
| [Same mean and variance, or finite log weights normalized by $\sum e^{\lambda_j}=1$](NORMALIZATION.md) | Every fixed finite family is determined by a finite prefix. No bound depending only on $d,m$ works in general. |
| [Arbitrary weights](DELAY.md) | Even nine fixed two-step flags in $\mathbb Q^3$ can agree with a competitor through any prescribed prefix. Varying one jump on a fixed tenth line gives first disagreement at $3j+1$ for any $j\ge1$. At the limiting jump there is no disagreement. |

The last statement follows from an exact multiplicity calculation on a nodal cubic. The middle statement uses alternating multilinear forms to expose the partial sums of each weight list. Normalization then lets finitely many integer comparisons isolate the reference lists.

## What else can be read out?

* **Labelled ranks.** If the observation gives only dimensions, we lose position in $V$. But for $m\ge2$, ranks of all labelled subfamilies through degree $2m-3$ recover every intersection dimension and every later rank. [The rank formulas](RANKS.md) also work in expectation for independent draws of the entire arrangement with a common alternative index across draws.
* **Likelihoods.** On a finite alphabet, the maximum probability of each word across a finite family of laws determines every distinct law. A finite prefix suffices exactly when the distinct supports form an antichain. [The support criterion](NORMALIZATION.md#4-exact-boundary-for-a-finite-family-of-probability-laws) also holds for normalized flags with missing support.
* **Mixtures.** For a law on at most $m$ real subspaces with orthogonal projectors $P_A$, the range of $\mathbb E P_A^{\otimes m}$ gives $R_m$. The [whole operator](LAWS.md) determines the law, including masses and nested subspaces, among all competing laws.
* **Integer lattices.** Full-rank sublattices give the same convex separation argument on valuation scores, separately at each prime. [The arithmetic calculation](ARITHMETIC.md) also identifies integral filtrations with graded modules under this operation.

## What remains to connect

The [two-factor Lean source and its replay](CHECKS.md#earlier-formal-work) establish specific separation and rank statements under stated product inclusions. The [isolated Lean replays](lean/README.md) verify finite classification, least generators, the cover operation, transpose equivalence and upper bounds on finite premises and the rank of first wins. The remaining results, including the asymptotic lower construction, are written proofs. [Exact finite checks](CHECKS.md) test several calculations. No priority or publication claim is made.

For the Gaussian programme the next issue is whether the available replication identities supply the full cuts, or enough labelled rank probes to recover them. The finite-dimensional results require those observations explicitly. For stereochemistry, music and simplex counts, a transfer would require specifying the shared alternative, the independent slots and the aggregation rule, then proving what their composition actually measures.

## Reading the audit archive

Start with the [three-page brief](../pdf/convex-geometry-priority.pdf) or the [claim-by-claim audit](PRIORITY.md). The archive contains the convex geometry proofs, sources and checks. Links in the earlier notes to the separate Gaussian project expect its `gaussian-noise` directory alongside this collection.
