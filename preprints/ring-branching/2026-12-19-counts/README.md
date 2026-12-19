# The information in failed permutations

**Michael J Reale, Ph.D.** (Graviterra) and **ChatGPT Astra**

Research note · 19 December 2026 · Not peer reviewed

[Previous study on observation symmetry](https://github.com/graviterra/mathematics/tree/f01fe79949260ff7f4afba940c929ff00b7cef8b/preprints/ring-branching/2026-12-19) · [Lean proof of the failure law](TetraStereo/Combinatorics/UniversalRingNetworkSensorFailure.lean) · [Contact experiment](TetraStereo/Combinatorics/UniversalRingNetworkSensorRealized.lean) · [Download this supplement](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/ring-branching/2026-12-19-counts/reproduction.zip)

Suppose a test of each site permutation returns success or failure. A lab keeps the relative permutation between every ordered pair of failed tests. It discards the original test labels. What can be recovered?

**One histogram of relative failures recovers the entire surviving symmetry subgroup.** When several structures are measured, the sum of their within-structure histograms recovers the symmetries common to all of them. A separate question asks how many joint success tests identify the full distribution of groups. The answer involves the subgroup lattice. We give a single fixed-length framework in three dimensions on which the worst case can occur arbitrarily close to a symmetric reference.

## What to retain from failure

Let $G$ be a known finite group of candidate permutations. Suppose the successes form a subgroup $H$. This holds for the stabilizer of a complete distance table or a contact map within $G$. For each $x\in G$ record

$$
A_H(x)=\#\{g\in G:g\notin H,\ gx\notin H\}.
$$

The bin label is the relative permutation $g^{-1}(gx)=x$. All ordered pairs contribute with multiplicity, including self-pairs at the identity. The two events excluded from a bin are $g\in H$ and $g\in Hx^{-1}$. These two cosets are either identical or disjoint. Hence

$$
A_H(1)-A_H(x)=|H|\,\mathbf 1[x\notin H].
$$

Read the whole subgroup off the bins tied with the identity. At index two, the positive bins alone suffice. Above index two **every bin is positive**, so recording only whether a bin occurs destroys all discrimination. When $H=G$ the zero histogram has every bin tied, as it should. See [recover, full_support and index_two](TetraStereo/Combinatorics/UniversalRingNetworkSensorFailure.lean#L119).

For example, in the four-element group with three distinct nonidentity involutions $a,b,c$, each order-two subgroup gives two failures. The bins in the order $1,a,b,c$ are $(2,2,0,0)$ for $\{1,a\}$ and $(2,0,2,0)$ for $\{1,b\}$. Counts without displacement labels cannot tell the two apart.

## When the failures come from different structures

Let $A_{H,K}(x)$ count $g\notin H$ with $gx\notin K$. The successful rows excluded from this bin have overlap $H\cap Kx^{-1}$. If nonempty, the overlap is a translate of $H\cap K$. It is nonempty precisely for $x\in HK$. Therefore

$$
A_{H,K}(x)=|G|-|H|-|K|+|H\cap K|\,\mathbf 1[x\in HK].
$$

The maxima recover the ordered product $HK$, which need not be a subgroup. Switching the order leaves the whole histogram unchanged exactly when $HK=KH$. If the histogram is nonconstant, the gap between levels gives $|H\cap K|$. If $HK=G$ the histogram is flat and there is no gap to measure. For instance when $H=G$ the histogram is zero for every $K$. The two individual failure counts together with the identity bin still give the intersection order. See [levels, identity, peak, flat and reversal](TetraStereo/Combinatorics/UniversalRingNetworkSensorFailure.lean#L73).

There is a different experiment in which we only compare two failures **within** each sample and then erase the sample names. Write $H_j$ for the success group of sample $j$. The starting label can have an unknown left offset $a_j$ in each sample because $(a_j g)^{-1}(a_j gx)=x$. For the pooled histogram $P$ we obtain

$$
\boxed{P(1)-P(x)=\sum_{j:x\notin H_j}|H_j|,\qquad
\{x:P(x)=P(1)\}=\bigcap_j H_j.}
$$

There is no cancellation between different structures. Pooling arbitrary cross-sample pairs would change the experiment. The relative labels must be in common coordinates. Missing pairs, inconsistent right offsets and measurement errors are outside this theorem.

For a ring, take $H_j$ to consist of the graph permutations preserving the full metric of placement $j$. The earlier anchored common-matching decoder is correct for every compatible hidden marking exactly when **every nonidentity reference candidate has a strictly submaximal pooled count**. The histogram certifies the ability of the matching test to identify the marked group. Identifying the group for a particular hidden marking still requires the matching observations. Different markings can have the same group. See [loss_mass, common and decoder](TetraStereo/Combinatorics/UniversalRingNetworkSensorPool.lean#L30).

## How many symmetries must be tested together?

A pooled maximum identifies the intersection. Recovering the entire population is a stronger goal. Let $f(H)$ count the structures with exact observation group $H$. A positive test on a finite list $U$ of permutations reports the aggregate number of structures on which they **all** survive,

$$
C_f(U)=\sum_{H\supseteq U} f(H)=\sum_{H\ge\langle U\rangle}f(H).
$$

The order of a test is the number of distinct permutations on its list. An empty list reports the total population. Consider arbitrary natural-number populations on the subgroup lattice.

* **A fixed collection of tests identifies every population exactly when every subgroup occurs as the subgroup generated by some test list.** One list per subgroup suffices. The test for the trivial subgroup can be supplied by a known total.
* **The minimum maximum order is the largest minimum number of generators among the subgroups.** It is at most $\lfloor\log_2 |G|\rfloor$, since every genuinely new generator at least doubles the generated subgroup. For $G=(C_2)^r$ the exact order is $r$.
* **Adaptivity cannot improve the worst-case count.** One fixed input forces every correct deterministic strategy to test all subgroups, with the trivial one exempted if the total is supplied. This is a worst case over populations of unrestricted size.

Why is every subgroup needed? A list measures the sum above its generated subgroup. These upper sums determine every exact count by descending subtraction. Conversely, for each omitted subgroup $H$ one can invert a unit change at that single upper sum and split the resulting integer coefficients into two nonnegative populations. Their counts at $H$ are one and zero, yet they agree on every test whose list generates a different subgroup. The two populations have equal totals if $H$ is nontrivial. Adding the first population of each such pair produces one common adversarial input. Replacing just one summand leaves every answer along a decision path unchanged if the path never tests the omitted subgroup.

See [the exact design theorem](TetraStereo/Combinatorics/UniversalRingNetworkSensorDesign.lean), [exclusive populations](TetraStereo/Combinatorics/UniversalRingNetworkSensorLower.lean), [adaptive decision trees](TetraStereo/Combinatorics/UniversalRingNetworkSensorAdaptive.lean), [the doubling bound](TetraStereo/Combinatorics/UniversalRingNetworkSensorShort.lean) and [the sharp binary family](TetraStereo/Combinatorics/UniversalRingNetworkSensorRegularRank.lean).

### A three-record ambiguity

In $G=C_2\times C_2$ compare one copy of each of its three order-two subgroups with two copies of the trivial subgroup and one copy of the whole group.

| Test | Three different order-two subgroups | Two trivial, one full |
| --- | ---: | ---: |
| Total records | 3 | 3 |
| Any one nonidentity permutation survives | 1 | 1 |
| Two specified distinct nonidentity permutations both survive | 0 | 1 |
| Exact full group | 0 | 1 |

Every individual test agrees. Any distinct pair of nonidentity tests asked jointly separates the populations. See the [verified example](TetraStereo/Combinatorics/UniversalRingNetworkSensorKlein.lean).

### A restriction imposed by attainable geometry

Suppose two histograms first disagree on a shortest list of $k$ permutations. Their masses on **every one of the $2^k$ binary patterns** on this list must differ. To see this, prescribe some of the successes and some failures. Splitting the count for a shorter prescription by the next flag gives two counts with equal sum across populations. A discrepancy on one side therefore forces one on the other. Repeating this starting from the all-success pattern forces the whole cube.

Consequently, if all possibly different groups lie in a family of size less than $2^{d+1}$, tests up through order $d$ suffice. More generally, the same holds whenever no larger list realizes all its binary patterns in that family. This is a sufficient bound for restricted families. The unrestricted optimum above uses subgroup generation. See [mixed counts](TetraStereo/Combinatorics/UniversalRingNetworkSensorCounts.lean) and [first_shatters and sparse_recovery](TetraStereo/Combinatorics/UniversalRingNetworkSensorShatter.lean).

## One contact experiment realizes the full subgroup lattice

Use four points $A=(0,0,0)$, $B=(3,0,0)$, $C=(0,2,0)$ and $D=(0,-2,0)$. Lock $AB$ and join every other vertex to both $A$ and $B$. The triangles share the edge $AB$. For each $i\in G$ add a tip with a distinct constant $x_i\in(0,1/8)$. Given $H\le G$, put

$$
q_i(t)=(x_i,y_i,\sqrt{1-x_i^2-t^2}),\qquad
y_i=\begin{cases}t & i\in H,\\ -t & i\notin H.\end{cases}
$$

Both incident squared lengths, $1$ and $10-6x_i$, are independent of $H$ and $t$. At zero the mirror exchanging $C,D$ preserves the metric. For $0<t<1/4$, all nonidentity metric permutations disappear. The two readings

$$
d(C,q_i)^2=5-4y_i,\qquad d(D,q_i)^2=5+4y_i
$$

place each tip strictly on one side of the common cutoff $d^2<5$. Measure contact symmetries within the faithful action of $G$ by left translation on tip indices, fixing the four anchors. The stabilizer of the subset $H$ under this action is exactly $H$. All groups occur with the same graph and the same lengths in every neighborhood of the same reference. Thus the exact count design is necessary and sufficient for histograms of these placements too.

The translations preserve the unweighted bond graph. The varying tip lengths to $B$ distinguish those indices metrically even at the reference. The original mirror exchanges $C,D$ outside the tested action. This high-valence bar framework establishes a sharp mathematical example. Its point constraints impose no segment-exclusion condition or energy model. No fixed positive noise margin is claimed as $t$ tends to zero.

[Coordinate and symmetry proof](TetraStereo/Combinatorics/UniversalRingNetworkSensorRegular.lean) · [Sharp experiment in every neighborhood](TetraStereo/Combinatorics/UniversalRingNetworkSensorRealized.lean#L41)

## Verification

[The supplement](verification/README.md) has 12 new modules with 71 kernel-only checks. The local Lean 4.28.0 build used 76 project modules and cached dependencies. A separate replay from compiled imports checked the 12 additions. The [previous release](https://github.com/graviterra/mathematics/tree/f01fe79949260ff7f4afba940c929ff00b7cef8b/preprints/ring-branching/2026-12-19) includes the 64 shared dependencies. Historical priority has not been assessed.
