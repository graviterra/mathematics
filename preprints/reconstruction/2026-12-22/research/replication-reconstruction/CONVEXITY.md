# What independent composition can recover

**Graviterra** · Independent composition

[Paper](../../composition/article.pdf) · [Classification](THEOREM.md) · [Measurements](MEASUREMENTS.md) · [Decoder](DECODER.md) · [Maximum premise](CEILING.md) · [Rank tradeoff](FRONTIER.md) · [Formal scope](lean/README.md)

**[Prior work and candidate contributions](PRIORITY.md)** · [Illustrated summary](../pdf/convex-geometry-priority.pdf)

The finite classification below uses established representation and unique-generation results. The audit led to several theorems about generalized convex shellings. These allow an auxiliary set of points in addition to the labelled points. Separating the two hulls costs at most [one point and one dimension, sharply](SEPARATION.md). Other notes cover [recognition from rooted stems](SHELLINGS.md), [realization spaces](SHELLING-SPACES.md), [sharing auxiliary points](AUXILIARY.md) and [nonnegative factorizations](FACTORIZATION.md). The [lattice-free pyramid theorem](PYRAMIDS.md) is a separate consequence of the finite-budget construction. The [sharper three-level result](TERNARY.md) gives a limit for the largest first-win cost even when every subset is eventually closed.

## 1. Which closures, and which generators?

**Exactly the finite convex geometries** arise under the following observation rule. Keep one alternative fixed across copies, allow concatenation of any two tests with scores adding, and observe the maximum over alternatives. Identify identical score profiles and distinguish the empty family. With finitely many primitive scores $f(x)\in\mathbb R^d$, a nonempty word is described by its counts $c\in\mathbb Z_{\ge0}^d\setminus\{0\}$. Then
$$
 H_A(c)=\max_{a\in A} c\cdot f(a),\qquad
 C_N(A)=\{x:c\cdot f(x)\le H_A(c)\text{ whenever }1\le|c|\le N\},
 \qquad C_\infty(A)=\bigcap_{N\ge1} C_N(A).
$$
Use maximum $-\infty$ on the empty set. Two lists have identical observations through a given budget precisely when their closures at that budget coincide. For nonempty $A$ in a finite catalogue, separation and density of rational frequencies give
$$
 x\in C_\infty(A)\quad\Longleftrightarrow\quad
 f(x)\in\operatorname{conv} f(A)-\mathbb R^d_{\ge0}.
$$
Equivalently **one mixture** of the alternatives must dominate $x$ on every probe. Its coefficients need not be observed mixing proportions.

A finite convex geometry is an empty-set-closed closure with **anti-exchange**. If two labels outside the closure of $A$ could each hide the other when added to $A$, they must be the same label. Here is what makes that happen. On a test $t$ exposing one of them over $A$, both must attain the same strict win. Append any test $u$ to $k$ copies of $t$. For large $k$ the old alternatives cannot catch up. Equality of the two augmented maxima therefore forces the labels to agree on $u$ as well.

Conversely every maximal chain of closed sets of a finite convex geometry adds one point at a time. Give each chain a probe with exponentially increasing scores along its order, using a base greater than the catalogue size. A chain through $C(A)$ separates every outside point. Each point in $C(A)\setminus A$ scores below the average on $A$ on every chain, so even concatenations cannot separate it. This is the [classification proof](THEOREM.md), including sources for the classical representation and unique generation results.

**The closure determines the least generator.** For a closed set $D$, put
$$
 E(D)=\{x\in D:x\notin C_\infty(D\setminus\{x\})\}.
$$
It consists of the strict winners over the other labels of $D$. Every generator contains these extreme points. They generate $D$ because any maximal proper closed subset of $D$ omits exactly one point, which must be extreme. Thus the complete answer to the inverse problem on a finite catalogue is
$$
 \boxed{C_\infty(A)=D\quad\Longleftrightarrow\quad E(D)\subseteq A\subseteq D.}
$$
Under an irredundancy promise the answer is $E(D)$. Among unrestricted sets the original list is uniquely determined precisely when $E(D)=D$. Multiplicities are invisible. The [decoder by limits](THEOREM.md#3-what-can-we-recover-from-the-observations-alone) even extracts the winning profiles from the maximum table without the list.

**The observation rule matters.** With only pass/fail tests and conjunction the answer is topological closure, specializing on finite distinguishable catalogues to down-sets of a partial order. The [subspace theorem](SUBSPACES.md) recovers the maximal antichain of a nonempty finite family by its product separators. At the other extreme a fixed compression after every composition can realize every finite closure. [Infinite families](INFINITE.md) need an additional generation condition $C(E(D))=D$, and the [representation problem](REALIZATION.md) also changes.

## 2. Which numerical profiles do the measurements force?

Now forget the catalogue. We see finitely many pairs $(p,H(p))$, where $p$ is a word of nonnegative counts and $H$ a maximum over an unknown finite nonempty list of vectors in $\mathbb R^d$. Three different questions have sharp answers.

**Can I certify one point?** Form $P_E=\{x:p\cdot x\le H(p)\text{ for }p\in E\}$. Without any size bound a point is forced precisely when an observed supporting face of this polyhedron is a singleton. If none is a singleton at the proposed point, we can avoid it by choosing one substitute on each face. For $d\ge2$ these are the sharp [certificate sizes](CERTIFICATES.md).

| Data allowed | Entries sufficient to force one point |
|---|---:|
| Only measurements from the given panel | $2d-1$ |
| Allow disjoint pairs of old words to be replaced by their sums | $d+1$ |
| Lower bound even with arbitrary new directions | $d+1$ |

Indeed, take $d$ independent count directions $b_j$ and $c=\sum_j\lambda_j b_j$ with all $\lambda_j>0$. If $H(c)=\sum_j\lambda_j H(b_j)$ then every maximizer at $c$ must solve all $d$ equations $b_j\cdot x=H(b_j)$. The proof that pair sums suffice to get this certificate is a lemma on positive spanning sets. For $d\ge3$ almost doubling the allowed length can be necessary.

**When is the whole family recovered?** Suppose the actual basis has $k$ members. Let $R$ be the first budget at which each has a strict win and the words it maximizes, ties included, span $\mathbb R^d$. Among lists of size at most $k$ the required budget satisfies
$$
 \boxed{R\le N_k\le2R.}
$$
The upper factor is attained even with four probes and six profiles. The key observation is $H(p+q)=H(p)+H(q)$ precisely when the words share a maximizer. A set of $k$ pairwise incompatible words occupies every slot. Linear equations then recover each unique winner from its compatible words.

With **one extra slot**, the answer depends on the arithmetic of the facets of $P=\operatorname{conv}(A)-\mathbb R_{\ge0}^d$. Any prefix still allowing a point outside $P$ can be matched by adding just that one point. An irrational facet ray makes every finite prefix inconclusive. For instance $(1,0),(0,\sqrt2)$ are determined among pairs at three copies. They are never determined among triples at any finite budget. The [finite decoder and exact cutoff](DECODER.md) cover every size cap and handle ties.

**How many entries suffice if we can select the words?** This counts measurements needed to certify a proposed basis, with no prior cap on word length. For $d\ge2$ and a true basis of size $k$ we obtain the following [measurement theorem](MEASUREMENTS.md).

* With exactly $k$ available slots, $kd$ entries suffice. This is exact when no rational word gives a tie. The construction orders one strict exposure for each profile and places $d-1$ nearby measurements so that each base winner loses at every later group. Solve the groups in reverse order.
* For a particular basis, the [exact saving from ties](SIMULTANEOUS.md) has a rank formula. For a selection $U$ of tie words let $r_i$ be the rank of the selected words where profile $i$ is a maximizer and $t$ the number of indices with $r_i>0$. The minimum panel size at capacity $k$ is $kd+\min_U(|U|+t-\sum_i r_i)$. For two profiles, if all measurable ties span dimension $r$, the result simplifies to $\min(2d,2d-r+2)$. Every planar basis requires exactly $2k$.
* With any spare capacity and rational facet normals the exact answer is $f+k$, with $f$ the number of facets of $P$. One must certify both the supporting planes and the vertices. At a prescribed finite budget an exact covering formula replaces this count.

The [sharp range with spare capacity](FACET-COUNTS.md) comes from compactifying the downward hull using a simplex at infinity. Write $F_d(p)$ for the facet count of a cyclic $d$-polytope on $p$ vertices, and let $p_d(k)$ be the first $p$ with $F_d(p)>k$ for $k\ge2$. Set $p_d(1)=d$. Among bases admitting finite certificates and with $d\ge2$, the extremes of the required measurement count are

| Task | Best case | Worst case |
|---|---:|---:|
| Force all $k$ profiles, allowing extras | $k+p_d(k)$ | $k(d+1)$ |
| Determine the basis with $k$ slots | $\min(kd,k+p_d(k))$ | $kd$ |
| Determine the basis with any spare slots | $k+p_d(k)$ | $k+F_d(k+d)-1$ |

For $d=4,k=100$, every basis can be certified with 400 measurements at capacity 100. Allow 101 profiles and even a nonnegative integer basis can need 5,351 measurements. Both best and worst counts in the last row are attained with integer profiles.

**Can we actually find the profiles?** For nonnegative rational scores, [adaptive discovery](DISCOVERY.md) recovers the basis without knowing its size or any denominator bound. It takes at most $f+2dk-1$ exact queries. Test the facets of the hull found so far. Each failed check supplies a region where someone new must win. A strict failure of $H(p)+H(q)=H(p+q)$ lets us split a search into two smaller searches guaranteed to return different profiles. For fixed $d\ge4$ the worst-case bound and the facet lower bound have the same leading term as $k$ grows.

The [runnable decoder](checks/discover.py) recovers all 15 profiles of the four-probe example using 173 queries. Its longest word costs 55,419 copies. [The transcript check](DISCOVERY.md#5-replaying-the-search-with-integer-words) verifies the answer from the returned measurements alone.

This counts queries, with no bound on their word lengths. For [an unknown pair](ADAPTIVE-PAIR.md) of incomparable nonnegative real profiles, $2d+1$ queries are necessary in the worst case and $2d+2$ suffice. For $d=2$ exactly five suffice. For $k\ge3$ even in the open unit box, there is no uniform query bound over arbitrary real bases. Knowing the size $k$ still lets a decoder finish at each particular instance.

## 3. One more copy can change which labels are indispensable

Take the following table. Each row is a label and each column is a test.

| Label | 1 | 2 | 3 |
|---|---:|---:|---:|
| $A$ | 1 | −3 | −3 |
| $B$ | −1 | 2 | −3 |
| $C$ | −1 | −3 | 2 |
| $D$ | −3 | 1 | 1 |
| $z$ | 0 | 0 | 0 |

The least generator of the full set grows from $\{A,B,C\}$ at one copy to $\{A,B,C,D\}$ at two and all five at three. For two copies or fewer the root $z$ is blocked on every word. Deleting $A,B,C,D$ exposes it respectively on words $1,12,13,23$. Thus **all four rivals are necessary**. At word $123$ their totals are $-5,-2,-2,-1$ and the root wins strictly. Both decisive closures have unique generators. Uniqueness alone cannot tell you that the answer has stabilized.

### The exact largest temporary rule

Let $H(d,N)$ count the largest possible number of rivals in an inclusion-minimal premise hiding one root at budget $N$ with $d$ probes. Let $J(d,N)$ require in addition that this be the only nontrivial rule at $N$ and that the closure become the identity at $N+1$. The score table can depend on $N$.

| Probes | Largest temporary premise at finite budget | Permanent maximum |
|---|---|---:|
| 1 | No disappearance, $H=1$ | 1 |
| 2 | 2 at every budget | 2 |
| 3 | $3,4,5,5,\ldots$ | 3 |
| $d\ge4$ | $2^d-2$ at every $N\ge9d+20$ | $d$ |

For $d\ge4$ the finite answer is also an upper bound at **all** budgets. It is attained with every prefix a convex geometry. For four probes equality already occurs at $N=29$ and every $N\ge38$. For six probes it occurs at $N=65$ and at every $N\ge74$. These are sufficient thresholds. The [exact eventual theorem](CEILING.md) gives additional exit times. See also [small dimensions and transport](FINITE-STABILIZATION.md).

At unlimited degree the root wins precisely when strict linear inequalities are feasible on the continuous frequency simplex. Helly's theorem bounds the size of a permanent minimal obstruction by $d$. The inequalities $w_i<1/d$ attain it for $d\ge2$. Every fixed finite table eventually stabilizes, because there are only finitely many comparisons and each possible win has a shortest word. Optimizing over the table before taking the limit gives a different answer.

### The tradeoff with the first winning words

Suppose $m$ rivals minimally hide the candidate. Collect all the count vectors of its first strict wins at $N+1$ into $W$. Their real linear rank $r$ is one plus their affine dimension. Then
$$
 \boxed{m+r\le2^d-1.}
$$
For **every** $d\ge4$, $N\ge9d+20$ and $1\le r\le d$, [the rank construction](FRONTIER.md) attains equality with exactly $r$ linearly independent first wins, nonnegative integer scores and no ties through the exit. The [rank upper bound](NEAR-PARITY.md) is kernel-checked. Some ranks are attained much earlier. With six probes the whole eventual tradeoff is

| Independent first wins | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Largest minimal premise | 62 | 61 | 60 | 59 | 58 | 57 |

**Why equality is so restrictive.** At $m=2^d-2$, relaxed contact vectors for the rivals, zero and a first winning vector $q$ represent each parity exactly once. Their convex hull has no other lattice points. The origin is adjacent to every vertex except $q$. [Parity descent](DESCENT.md) proves the converse. Choose the representative $p(x)$ of the same parity as a strict integral solution $x$. The midpoint $(x+p(x))/2$ is integral, remains strict and gets at least twice as close to the hull. Repetition reaches $q$. Consequently every strict win has the form
$$
 x=q+\sum_{j=0}^{s-1}2^j(q-p_j).
$$
In the explicit examples $q$ dominates every representative coordinatewise, so **every future winning word contains all the counts of the first one**. The construction uses a [fixed list of integer points and signed cubes](CEILING.md), with an [alternative check by supporting faces](FACES.md). See also the [slice obstruction](PROJECTIONS.md) and [a bound using only original deletion witnesses](COLLISIONS.md).

**Two strict drops.** With four probes, [the exact values](FOUR-PROBES.md) for budgets one through eleven are
$$
 4,\ 7,\ 12,\ \mathbf{11},\ 12,\ 12,\ 13,\ \mathbf{12},\ 13,\ 13,\ 13 .
$$
The first four have short direct proofs. The rest combine constructions with [finite integer exclusions](FOUR-SPECTRUM.md). If the primitive edge directions at the top form a lattice basis, [a further classification](SMOOTH-FOUR.md) forces at least 29 copies for fourteen rivals and gives precisely three configurations at that budget. A [quotient-volume bound](QUOTIENT-FOUR.md) controls simple vertices of higher index. At budgets up to 29 the integer checks also exclude simple top vertices of indices two through six. The unrestricted earliest budget is open here.

### Uniformly over short and long budgets

Write $P(d,N)=\sum_{j=1}^{\min(d,N)}\binom dj$. Then $J=H$ for $1\le N<d$. As $d\to\infty$ uniformly over all positive finite budgets,
$$
 \boxed{J(d,N)\sim H(d,N)\sim P(d,N).}
$$
The [relative error](FINITE-ADAPTIVE.md#5-uniform-relative-error) is $O(((\log d)^2/d)^{1/3})$. The [integer construction](INTEGER-TABLES.md) gives the equivalence with scores in $[0,21(N+2)]$. See also [immediate disappearance](ABRUPT.md).

### Why the binomial sum appears

Tighten the description of a minimal failure by lowering each threshold as far as possible while preserving failure. Each inequality now has its own tight frequency satisfying the others strictly. Their hull contains no other available frequency and each is extreme. Conversely every such empty configuration gives a minimal failure of at least that size. This [discrete Helly reduction](FINITE-HELLY.md#1-reduction-to-empty-polytopes) replaces the score-design problem by a question about integer counts.

Choose shortest count vectors. Their odd coordinates give nonempty subsets of size at most $N$. Two such subsets cannot agree. Otherwise the midpoint of the two count vectors is integral, still affordable, and normalizes to a strict mixture of two contact frequencies. This contradicts emptiness and proves $H\le P$.

Three constructions explain why so little is lost.

1. [A translated cube](FINITE-THRESHOLD.md) puts a large fraction of parity patterns just below the budget and leaves a new corner for the next copy. The fraction $H/2^d$ tends to $\Phi(2s)$ at $N=d/2+s\sqrt d+o(\sqrt d)$, where $\Phi$ is the standard normal distribution function. This normal curve comes from counting subsets.
2. [Randomly chosen blocks](FINITE-UNIFORM.md) retain almost all affordable subsets even well below the middle. They force a common coordinate in every putative mixture with small enough support.
3. [A variable-length prefix of positive counts](FINITE-ADAPTIVE.md) reduces the error near the middle to at most one binomial layer for $N\le d/2$. It also gives a uniform additive error at most $(\sqrt{2/\pi}+o(1))/\sqrt d$ relative to the binomial distribution function.

### A certificate attaining the rank bound

With six probes and ten copies the [58-rival table](checks/six-probes-ten.json) has a blocker at all 8,007 old count vectors and a separate deletion witness for each rival. Exactly five of the 4,368 count vectors at cost eleven are wins. These span affine dimension four, so $58+5=63=2^6-1$. The [explicit construction](FIRST-WINS.md#5-a-six-probe-example-attaining-the-bound) is optimal under the requirement $s\ge4$. Without the rank condition the bounds at this budget are 59 and 62 by the [59-rival construction](THIRTEEN.md#5-a-comparison-at-fixed-probes-and-budget). In this table the only dependency vanishes, so the number of probes needed to realize the observed closure permanently drops from 58 to two.

### An earlier exit with 53 necessary rivals

With six probes at budget six, the [score table](checks/six-probes.json) has a strict blocker at every one of 923 nonempty count vectors. Each of its 53 rivals has a separate deletion witness. At $(2,2,2,1,0,0)$ the root beats the best rival 192 to 178. The largest individual entry is 75. Consequently
$$
 53\le J(6,6)\le H(6,6)\le62.
$$
This is a lower-bound example. The same six physical probes give a closure whose [minimum permanent probe count](DUALITY.md#3-a-sharp-obstruction-with-only-one-possible-dependent-point) is 53 at budget six and two at budget seven. This count asks how many primitive tests a redesigned experiment would need to keep that stage's closure forever.

## 4. Further results by question

| Question | Results and proofs |
|---|---|
| How do closures themselves compose? | [The product of slots](PRODUCT.md) characterizes the fastest escape by covering a family with sets avoiding the candidate. Iteration multiplies the number of slots. [Channels](CHANNELS.md) and [coloring](COMPOSITION-COLORING.md) separate freely mixed tests from tests kept in separate groups. |
| Which initial and terminal closures can occur together? | [Transitions](TRANSITIONS.md) gives an exact feasibility test. With unrestricted redesign any feasible transition on $n$ labels can finish by $\max(1,n-1)$ copies. [Directed cycles](COVER-OBSTRUCTIONS.md) give forbidden examples of unbounded size. |
| How many primitive tests does the closure require? | [Probe counts](PROBES.md) gives the geometric formulation. [Transpose duality](DUALITY.md) preserves the homotopy type of the complex of families beaten simultaneously by the root. [One root](ONE-ROOT.md) and [blocks](BLOCK-CHECKS.md) give specific optimal designs. |
| How long can a temporary closure look permanent? | [A constant interval of arbitrarily large ratio](PLATEAU.md) is possible even with two-premise rules. [Three probes](PLATEAU-THREE.md) already allow a temporary closure requiring arbitrarily many probes for permanent realization if only one label can become dependent. |
| Can we prescribe the entire history? | [First wins](HISTORIES.md) characterizes histories with free leaves. If no pair can be beaten through two copies, a joint win on $m$ leaves needs at least $2^m-1$ copies, sharply. For [longer prohibitions](HISTORIES-LONGER.md) the [ordered-gain bounds](HISTORIES-ENERGY.md) give exponential base three at three copies. |
| What does a margin guarantee? | If $R$ is the largest range of any rival-minus-root row and $k=\min(N,\lfloor d/2\rfloor)$, the [sharp loss of per-copy margin](MARGINS.md) is $Rk(d-k)/(dN)$. Equality requires at least $\binom dk$ rivals. The [number of score levels](DEEP-MARGIN-LEVELS.md) needed for equality depends on both parameters. |
| Which delays come from the numbers themselves? | [Copy cost](GEOMETRY-COST.md) and [critical rates](DEEP-CRITICAL-RATES.md) treat fixed scores and perturbations. Even after optimizing scores, the worst cutoff is doubly exponential in the number of labels at [two tests](DEEP-TWO-SCORES.md) and [each larger fixed number](DEEP-HIGHER-SCORES.md). The realization spaces are studied [in the plane](DEEP-TWO-SCORE-TOPOLOGY.md) and [in higher dimension](DEEP-LIFTED-SCORES.md). |
| Which parts extend to the original examples? | The [original reconstruction guide](README.md) links [subspaces](SUBSPACES.md), [labelled ranks](RANKS.md), [filtrations](FILTRATIONS.md), [normalized flags and likelihoods](NORMALIZATION.md), [projector laws](LAWS.md) and [lattices](ARITHMETIC.md). See [finite cutoffs](BOUNDS.md), [spectral restrictions](SPECTRA.md), [late disagreement](DELAY.md) and [planar flag circuits](GEOMETRY-PLANAR-CIRCUITS.md). |

## 5. Evidence and remaining questions

The [seventeen Lean modules and seven replay logs](lean/README.md) cover finite classification, least generators, the cover operation, transpose equivalence, the parity and rank upper bounds, conditional descent and a concrete four-probe construction with fourteen necessary rivals. [Exact calculations](checks/README.md) check particular tables and finite enumerations. The measurement theorems, the all-dimension lower bounds, the asymptotic results and transport are written proofs. [Further checks](CHECKS.md) include earlier work on subspaces and flags. Links there into the neighboring Gaussian project refer to the original workspace, outside this archive.

We have not determined every finite $H(d,N)$ or proved equality with $J(d,N)$ in the whole intermediate range. The optimal uniform error is open here, as is the exact general first joint win time for longer pair prohibitions. The results assume the stated tests and observations. Applications to a specific Gaussian experiment or to stereochemical observations require a separate proof that those data supply the assumed tests. No priority or publication claim is made.

After unpacking the archive, run `cd replication-reconstruction && sha256sum --check MANIFEST.sha256` from the extraction directory to verify the files, including the paper.
