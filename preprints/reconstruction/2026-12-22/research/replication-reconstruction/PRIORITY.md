# What appears new about the convex geometry results?

**Graviterra** · Independent composition

[Three-page brief](../pdf/convex-geometry-priority.pdf) · [Research guide](CONVEXITY.md) · [Separation](SEPARATION.md) · [Recognition](SHELLINGS.md) · [Realization spaces](SHELLING-SPACES.md) · [Auxiliary points](AUXILIARY.md) · [History theorem](HISTORIES.md) · [Rank theorem](FRONTIER.md) · [Verification scope](lean/README.md)

## 1. Short verdict

**The finite classification and recovery of the least generator should be presented as a synthesis of established mathematics.** The strongest candidates for a contribution concern what it costs to represent one convex geometry, what extra conditions must hold simultaneously at its different roots, and what sequences of closures can come from the same experiment.

The distinction between the original collection and the results obtained during this audit matters. Here is the order in which I would present the evidence.

| Question | Result with no exact antecedent located in the search | Origin |
|---|---|---|
| What does separating the auxiliary hull cost? | At most one extra dimension and one extra point. Both are necessary in the same example in every dimension $d\ge2$, even allowing the other resource to be unbounded. For a single possible dependent label with nonempty auxiliaries in $d\ge2$, both extra costs vanish. | [Derived during this audit](SEPARATION.md) |
| Can one recognize generalized convex shellings? | In every fixed dimension $d\ge2$ recognition from the full rooted stem list is $\exists\mathbb R$-complete. The reduction separates one strictly separated auxiliary point from impossibility with any finite number. | [Extension during the audit](SHELLINGS.md) of the score reductions |
| What is the whole space of realizations? | An exact product formula for planar shellings of a family encoding uniform order types, including collinearities and any fixed number of auxiliary points. | [Shelling version derived during this audit](SHELLING-SPACES.md), using the [earlier score-space formula](DEEP-TWO-SCORE-TOPOLOGY.md) |
| Can different roots share auxiliary points? | Every $n$-label geometry uses $O(\sqrt n\,2^{n/2})$ auxiliary points if dimension can grow. In linear dimension some require $\Omega(2^n/n^{7/2})$. A factorization with shared columns characterizes the exact minimum. | [Construction](AUXILIARY.md) and [factorization](FACTORIZATION.md) derived during this audit |
| What do the first two budgets force? | For the prescribed one-root histories below, the earliest joint win across compatible experiments equals a minimum count of directed paths. One experiment attains the optimum on **every** subset simultaneously. | [Earlier collection](HISTORIES.md) |
| How slow can the best experiment be? | Even after all scores are redesigned, the worst optimal budget on $n$ labels for each fixed $d\ge2$ is doubly exponential in $n$. | [Earlier two-score](DEEP-TWO-SCORES.md) and [higher-dimensional](DEEP-HIGHER-SCORES.md) results |
| How large can a minimal premise be just before it disappears? | For $d\ge4$, $N\ge9d+20$, the exact maximum with first-win rank at least $r$ at $N+1$ is $2^d-1-r$. The matching construction is the substantial part. | [Earlier rank construction](FRONTIER.md), with a [pyramid consequence during this audit](PYRAMIDS.md) |
| What if each score has to be zero, one or two? | For $r$ probes and at most $r$ rivals the largest finite first-win cost has $r$th root asymptotic to $\sqrt r$. The coarse logarithmic order already follows from older matrix results. | [Sharper error and exact examples during this audit](TERNARY.md) |

The first four rows concern conventional finite convex geometries and generalized convex shellings. The next four use extra data or optimization over score experiments. The rank result has an independent interpretation in the geometry of numbers.

**Priority standard.** An exact match requires checking the object, quantifiers, allowed representations and input encoding. An immediate change of signs or coordinates does not count as a new theorem here. The negative search finding in the table means there is a written argument and no exact earlier result was identified in the sources examined. It cannot establish first discovery, publication priority, or independent expert acceptance. The scope and gaps are in Section 7.

## 2. What had already been proved

In the score model one label is held fixed across independently composed slots. A word with integer counts $c\ge0$ scores label $x$ by $c\cdot f(x)$. A set $A$ gives the maximum over its members. Write $C_N(A)$ for the labels whose addition never changes those maxima through cost $\sum c_i\le N$, and $C_\infty$ for all costs. Distinguish the empty family and identify identical profiles. For finite real score tables, separation and rational approximation give
$$
       x\in C_\infty(A)
       \quad\Longleftrightarrow\quad
       f(x)\in\operatorname{conv} f(A)-\mathbb R_{\ge0}^d.
$$

* **Anti-exchange, extreme points, unique least generators and order representations.** These are classical convex geometry results. See [Edelman and Jamison, The theory of convex geometries](https://doi.org/10.1007/BF00149365) and the [explicit unique-generation discussion in Kempner and Levit](https://arxiv.org/pdf/1607.02785#page=7). Once the closure is a convex geometry the sets generating a closed $D$ are exactly those between its extremes and $D$. The short amplification argument in [the classification proof](THEOREM.md) explains why the observation rule forces anti-exchange, including for tests with impossible outcomes.
* **Realizing every finite convex geometry.** [Richter and Rogers, Theorems 2 and 3](https://arxiv.org/pdf/1502.01941#page=3) already represent the prescribed orders by exponential ranks and prove that coordinatewise closure and convex hull plus the positive orthant agree on the catalogue. Negating the embedding gives precisely $C_1=C_\infty=C$. Combining their result with the first paragraph supplies the realization direction. Calling this merely an analogous idea would understate the overlap.
* **Strict winners.** For a piecewise-linear maximum on a simplex, the necessity and sufficiency of vectors winning strictly somewhere are already explicit in [Littman, Cassandra and Kaelbling, Theorem 2](https://cs.brown.edu/research/pubs/techreports/reports/95/cs95-19.pdf#page=7). A strict win persists at a rational frequency. Taking the union of two finite catalogues gives the comparison across catalogues. Multiplicity is invisible.
* **One-copy probe count.** The minimum number $p_1$ of scores realizing $C$ at one copy and forever is the classical convex dimension, the width of the copoints. See [Edelman and Saks](https://doi.org/10.1007/BF00143895) and [Knauer and Trotter, Theorem 3.4](https://trotter.math.gatech.edu/papers/158-Dimension_and_convex_geometries.pdf#page=7). The one-copy lower bound follows by refining tied orders, and the exponential representation gives the upper bound. For the down-set geometry of a poset the unlimited optimum is its order dimension. Its exponential separation argument is already present in the [monomial hull construction of Bayer and Sturmfels, Proposition 2.1 and Corollary 2.2](https://arxiv.org/pdf/alg-geom/9711023#page=6) after reversing exponents and signs. I would describe [the equality](PROBES.md#5-when-only-singleton-dependencies-matter) as a short consequence.
* **Stems.** A stem at $x$ is a minimal set of other labels generating $x$. In a generalized shelling with nonempty auxiliary set, [Hachimori, Corollary 2.2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1349-15.pdf#page=8) already gives size at most $d$. His [Theorems 2.3 and 2.4](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1349-15.pdf#page=9) give the planar chain graph criterion at one root and the bound $\sum_i(a_i-1)\le d-1$ for the largest stem sizes in distinct components. This includes the disjoint-block lower bound. The [exact finite frequency threshold](ONE-ROOT.md#2-two-probes-have-an-exact-combinatorial-and-arithmetic-criterion), exposure of every other leaf and [short block constructions](BLOCK-CHECKS.md) impose additional requirements.

## 3. New deductions about the classical representation problem

A generalized convex shelling represents the closure by
$$
 x\in C(A)\quad\Longleftrightarrow\quad
 p_x\in\operatorname{conv}\big(\{p_i:i\in A\}\cup Q\big),
 \qquad p_x\notin\operatorname{conv}Q.
$$
Its two hulls are separated if the convex hull of **all** labels misses $\operatorname{conv}Q$. Existence in unrestricted dimension is due to [Kashiwabara, Nakamura and Okamoto](https://doi.org/10.1016/j.comgeo.2004.05.001). [Okamoto's thesis, §2.6](https://people.inf.ethz.ch/emo/DoctThesisFiles/okamoto05.pdf#page=95) already records separable existence. It is important to count the resources in an arbitrary given representation.

### Sharp cost of separation

[The separation theorem](SEPARATION.md) changes any realization using dimension $d$ and $k$ auxiliary points into a separated one using at most $(d+1,k+1)$. It lifts the labels using a convex function vanishing on the auxiliary hull. One new point absorbs the slack in convexity. Projection back prevents unintended implications. [Hachimori](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1349-15.pdf#page=7) gives a one-dimension construction for empty kernel. [Okamoto, Lemma 6 and following remark](https://dopal.cs.uec.ac.jp/okamotoy/PDF/2003/eurocombfinal.pdf#page=4) already distinguishes separable and nonseparable planar cases.

What the example adds is **simultaneous sharpness**. In each $d\ge2$ there is one geometry on $2d+4$ labels with all singletons closed. It can use $(d,1)$. A separated realization requires dimension at least $d+1$ regardless of how many points are allowed, and at least two auxiliary points regardless of dimension. Both minima can be met together. In the [eight-label version](SEPARATION.md#2-eight-labels-force-both-increases) nine pair implications would force inconsistent linear orders. At one possible dependent label the construction of exposed leaves instead permits separation at the original cost for nonempty $Q$ and $d\ge2$.

### Fixed dimension and the full realization space

[Hoffmann and Merckx, Theorem 12](https://arxiv.org/pdf/1801.05992#page=16) treat ordinary point convexity, with no auxiliary points. [The complexity compendium, CG1 and CG7](https://arxiv.org/pdf/2407.18006#page=51) separates order-type realizability from ordinary convex geometry recognition. The new issue in [the shelling reduction](SHELLINGS.md) is to prevent an arbitrary choice of $Q$ from turning a negative instance positive.

For example the scores $(0,10),(1,4),(2,3),(3,1)$ on $0,1,2,3$ have positive oriented areas on $012,013,023$ and negative on $123$. The corresponding geometry has a single separated auxiliary point by the planar chart. Without auxiliaries, the pair $0,3$ generating everything forces collinearity. The strict betweennesses involving 0 put the four labels in order, which would force $2$ from $1,3$, contrary to the last sign. Thus hardness for the ordinary problem alone gives no hardness for the enlarged class.

In the plane the key elementary refinement of the stem bound is that **any** $q\in\operatorname{conv}Q$ preserves all maximum-size stems. For closed singletons this preserves everything. The anchored order type then forces a common separated point. In $d\ge3$ the reduction has a single possible dependent label. Its minimal premises are a perfect matching of pairs and selected triples. A separator against $Q$ must work against any one chosen $q$, so the matched pairs and signed triples force the original planar orientations. Compare [Kang and Müller on hyperplane sign realizability](https://doi.org/10.1007/s00454-012-9394-8) and [Peters, Theorem 4.2](https://arxiv.org/pdf/1602.08109#page=7). Signed pairs and dimension lifting have close precedents. The unbounded choice of auxiliary points, complete closure and sparsity of the premise sizes are material distinctions. The claimed complexity uses a **complete rooted stem list**. A listing of all closed sets could be exponentially longer.

For the planar family $C_\chi$ the [full realization space](SHELLING-SPACES.md), modulo all invertible affine transformations, is
$$
    \mathcal R(\chi)\times\mathbb R\times[0,\infty)\times\mathcal F_k,
$$
where $\mathcal R(\chi)$ fixes a triangle of the original strict order type and $\mathcal F_k$ consists of $k$ distinct named planar points with mean zero. The half-line includes the allowable collinearities. The auxiliary points vary in a common convex cell, giving the last factor. For a single auxiliary point this recovers every finite simplicial homotopy type with nonempty realization. [Mnëv's universality theorem](https://arxiv.org/pdf/1406.7831#page=7) supplies universality for the order types. The product and the control of weak signs identify the spaces for these specific shellings.

### Sharing auxiliary points

The original affine construction uses one auxiliary point per rooted circuit. [Chalopin, Chepoi and Knauer, Corollary 34](https://arxiv.org/pdf/2405.12660#page=16) use one per critical rooted circuit. Even with a single possible root, an arbitrary subfamily of middle-sized subsets of the other labels can be indispensable. Our [two-part construction](AUXILIARY.md) reuses points across those implications and across roots. The dimension grows. There is no resulting bound of order $2^{n/2}$ with dimension constrained to $n-1$.

[Hrubeš and Talebanfard, Lemma 5 and Theorem 6](https://arxiv.org/pdf/2105.11996#page=4) already split Boolean inputs and encode the incidence graph by neighborhoods. Their work also gives the exponents $1/3$ and $1/2$ for related Boolean separation costs. For monotone acceptance, a projected convex combination bounded by a Boolean input can use only half-assignments supported inside that input, so the same incidence argument applies. The extension here ensures consistency of **all** roots, using orders with closed prefixes to exclude unwanted implications.

[Hrubeš, §3.4 and Theorem 3.16](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=20) already studies the minimum nonnegative rank $R(f)$ of the shifted matrix $|S\setminus T|-\epsilon$ on accepted $S$ and rejected $T$. With $m$ free labels at one root the [shelling comparison](FACTORIZATION.md) gives
$$
              R(f)-2m\le a(C)\le a_{\rm sep}(C)\le R(f)+1.
$$
The exact all-root characterization optimizes over the separating rows and the stem coefficients, requiring common auxiliary columns and specified column masses. The antecedents for the method include [cone factorizations](https://arxiv.org/pdf/1111.3164#page=4) and [nonnegative monotone span programs](https://users.math.cas.cz/~pudlak/monotoneLP.pdf#page=12). The unrestricted real-coordinate worst-case exponent for $a(C)$ remains between $1/3$ and $1/2$ in this analysis. Polynomial bit budgets supporting the construction give $1/2$ up to polynomial factors.

## 4. Earlier results specific to independent composition

### Combining slots and prescribing several budgets

For a closure $C$ and a root $x$ write $\Delta_x(C)=\{A:x\notin C(A)\}$. The [slot product](PRODUCT.md) satisfies
$$
 \Delta_x(C\star D)=\{A\cup B:A\in\Delta_x(C),\ B\in\Delta_x(D)\}.
$$
At one root this is the established combinatorial join on a **common** vertex set. Repeated factors give secant complexes. [Sturmfels and Sullivant, Proposition 2.4 and Remark 2.9](https://arxiv.org/pdf/math/0506223#page=4) give the operation, and [Proposition 3.11](https://arxiv.org/pdf/math/0506223#page=10) gives the hypergraph coloring interpretation. Anti-exchange inheritance if even one slot has it is short, either from the escape argument or by restricting basic orders to open sets in the other slot. I would emphasize that the product is the universal lower bound for additive combinations, with a single zero-one construction attaining every escape simultaneously.

Having a product bound at every split is still insufficient for **one score table** to realize several prescribed stages.

* [Transitions](TRANSITIONS.md) gives a compatibility criterion for the one-copy and permanent closures. If feasible, a redesign with unrestricted probe count finishes by $\max(1,n-1)$ copies, sharply. In [a family of obstructions](COVER-OBSTRUCTIONS.md), the two-piece cover bound is already the identity for loopless graphs. A prescribed pair of closures is nevertheless realizable exactly for acyclic directed graphs, and then two copies suffice. Directed cycles give arbitrarily large minimal obstructions under restriction.
* [Histories](HISTORIES.md) characterizes the whole sequence for one root, with every other label exposed at cost one and unrestricted probe count. The balancing test for an individual assignment is a separation argument in the tradition of [finite cancellation conditions](https://math.berkeley.edu/~mattht/papers/extension.pdf#page=3). Realizing all the requested first wins simultaneously while retaining every permanent exclusion is the extra step.
* **Exact first-win law.** Suppose the root beats each leaf separately in one slot, no two together. Join two leaves by an edge if they still cannot be beaten together in two slots. For any nonempty set $S$, the earliest possible joint win is
$$
       \min_{\text{acyclic orientations }D\text{ of }G[S]}
                \#\{\text{nonempty directed paths in }D\}.
$$
  Single vertices count. One design attains these optima on all $S$. The recurrence $x_j\ge1+\sum_{i\to j}x_i$ comes from the comparison thresholds. This counts separate paths between the same endpoints. [Wigderson and Yehudayoff, p. 35](https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonYe_ML2016.pdf#page=7) already use the same path recurrence with edges reversed. In population recovery they take the maximum count at a vertex to bound error. Here the thresholds force an orientation, the **sum** of counts gives an unavoidable cost, and the minimum over orientations is attainable simultaneously for every subset. [Hakimi and coauthors](https://www.cs.ucr.edu/~neal/publication/Hakimi97Orienting.pdf#page=4) study reachable ordered pairs. On a clique of size $m$ the path count is $2^m-1$, while the number of reachable pairs of distinct vertices is $\binom m2$. With [a three-slot prohibition](HISTORIES-ENERGY.md) the least first-win cost has exponential base three. The exact integer minimum in that case remains open here.

### Score dimension, topology and optimized word length

The number $p_N(C)$ minimizes the number of score coordinates subject to $C_N=C_\infty=C$. The [simplex-facet characterization](PROBES.md#3-the-simplex-characterization) is a projective reformulation. The auxiliary hull is a particular simplex facet. Generalized shelling dimension permits arbitrary auxiliary hulls. These also differ from the dimension of a hyperplane-cell realization in [Geometry of convex geometries](https://arxiv.org/pdf/2405.12660#page=7).

**Transpose homotopy.** The unfiltered equivalence in [Duality](DUALITY.md) is a short consequence of earlier results. For a matrix $V$ use the simplex of column probabilities and take the union of the caps $(Vw)_i\le-\epsilon$. For sufficiently small $\epsilon>0$ its nerve is precisely the complex $K(V)$ of simultaneously negative row sets. The union is the complement in the simplex of an open convex set. By [Adiprasito and Björner, version 1, Proposition A.2.1](https://arxiv.org/pdf/1401.7301v1#page=20) it retracts to the subcomplex of faces fully in the union. A nonempty face $J$ lies there exactly when
$$
       \max_{w\in\Delta_J}\min_i(Vw)_i
        =\min_{p\in\Delta_{\rm rows}}\max_{j\in J}(p^\mathsf{T}V)_j
        \le-\epsilon,
$$
by minimax. This is $K(V^\mathsf{T})$, reducing $\epsilon$ for the finite set of faces if needed. The nerve lemma finishes the proof. A relation between pure entries alone would omit the mixtures. The explicit maps, applications to score lower bounds and formal proof merit separate credit. The one-root realization of arbitrary sign patterns by a large simplex also has a close precedent in [Giusti and Itskov](https://vitskov.github.io/homepage/papers/Giusti-Itskov-2014.pdf#page=10).

**Optimized delay.** [Goodman, Pollack and Sturmfels](https://doi.org/10.1145/73007.73046) already force exponentially many bits for coordinates of order types. More closely, [McDiarmid and Müller, Theorem 3.2](https://arxiv.org/pdf/1111.2931#page=13) force doubly exponential span by a linear number of cell signatures. [Kang and Müller](https://doi.org/10.1007/s00454-012-9394-8) and [Peters](https://dominik-peters.de/publications/euclidean_aaai.pdf#page=5) transfer this phenomenon to further representations. Neither a large coordinate nor a slow particular design suffices to establish a lower bound for the **best** word length. In the [planar proof](DEEP-TWO-SCORES.md) a strict win traps a rational between two original slopes even when other inequalities degenerate. In [higher dimensions](DEEP-HIGHER-SCORES.md) short witnesses force an integer sign representation with bounded minors. Only a linear number of selected positive comparisons against $d$ leaves each are needed, along with the matching exclusions. The general upper bound uses [quantitative polynomial optimization](https://arxiv.org/pdf/1112.0544#page=2). The claim is $2^{2^{\Theta_d(n)}}$ copies for the worst optimized example at each fixed $d\ge2$. The number of bits to write a count vector grows like its log cost at fixed $d$.

For the constructed score spaces the [planar homeomorphism](DEEP-TWO-SCORE-TOPOLOGY.md) has two possible choices of order, each a copy of $\mathcal R(\chi)\times\mathbb R^5\times[0,\infty)$. Each copy can itself be disconnected. The [higher-dimensional homotopy equivalence](DEEP-LIFTED-SCORES.md) has an additional $O(d-1)$ factor and uses a projective realization space. For $d>3$ it uses a different lifted geometry from the pair-and-triple construction. Neither description restricts the scores to those attaining an optimal budget.

### Restricted scores and margins

**Three levels.** The [earlier logarithmic estimate](GEOMETRY-COST.md) $\log T(r)=\tfrac12r\log r+O(r)$ can be obtained from the ill-conditioned matrices of [Alon and Vũ](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=14) and the sign changes of [Hansen et al., Lemmas 17–18](https://arxiv.org/pdf/1206.1751#page=9). Here $T(r)$ is the worst finite first-win cost with $r$ tests, at most $r$ rivals and scores in $\{0,1,2\}$. The [new construction during this audit](TERNARY.md) uses a directed Euler circuit and orthogonal blocks. It proves
$$
             \lim_{r\to\infty} \frac{T(r)^{1/r}}{\sqrt r}=1
$$
even requiring the permanent geometry to be the identity. The lower bound has a single nontrivial implication at the penultimate budget and the exact integer first-win cost is known on the constructed tables. The earlier $O(r)$ error could change the limit by a constant factor. This is an improvement in precision for a constrained measurement problem. I found no exact prior match.

**Margins.** [Reznik, Proposition 2](https://arxiv.org/pdf/1008.3597#page=3) computes the fixed-denominator covering radius in the large-budget regime, and [Böcherer and Geiger, Proposition 2](https://arxiv.org/pdf/1307.6843#page=6) give related rounding results. The equal half-subset example is related to [Althöfer's game](https://doi.org/10.1016/0024-3795(94)90357-3). The more distinctive claims in [the sharp margin theorem](MARGINS.md) are equality with **all shorter words** available and the necessity of at least $\binom dk$ rivals for positive maximal loss, $k=\min(N,\lfloor d/2\rfloor)$. With closed singletons and a delayed win, [the exact level thresholds](DEEP-MARGIN-LEVELS.md) are three for $d=2$ or $N\le\lceil d/2\rceil$, four for $d=3,N>2$, and five in the remaining cases $d\ge4$. The [critical-rate examples](DEEP-CRITICAL-RATES.md) concern changes in the cost of the same implication under unchanged strict rankings. Priority for this last group is less certain.

**Separate channels.** The covering argument in [Channels](CHANNELS.md) is close to the meet-irreducible covering principle in [Ganter, Hanika and Hirth](https://arxiv.org/pdf/2302.09101#page=7). The [explicit graph construction](COMPOSITION-COLORING.md) is more specific. Any finite nonempty graph has a corresponding geometry requiring its chromatic number of binary channels, yet admitting one three-level channel. For a graph with edges the exact one-channel slot counts are one with four levels, two with three freely spaced levels and three with the fixed alphabet $\{0,1,2\}$. This is a comparison of measurement rules on the same geometry.

## 5. The finite extremum belongs to discrete geometry as well

The [empty-polytope reduction](FINITE-HELLY.md) identifies the maximal size $H(d,N)$ of a minimal premise with a discrete Helly number on
$$
             S_{d,N}=\{p/|p|_1:p\in\mathbb Z_{\ge0}^d,\ 1\le |p|_1\le N\}.
$$
This is a bounded-denominator rational simplex, related to [multidimensional Farey sequences](https://arxiv.org/pdf/1207.0954#page=1) with the boundary included. The discrete characterization itself is [Hoffman and Averkov's theorem, summarized in Lemma 2.2 here](https://arxiv.org/pdf/1508.02380#page=4). The permanent bound $d$ comes from ordinary Helly in a $(d-1)$-simplex.

**Upper bound.** Suppose deleting any rival allows a win by cost $N$, but the first win against all $m$ occurs at $T>N$ with count vectors of rank $r$. [The new short derivation](PYRAMIDS.md#1-the-rank-bound-from-discrete-helly-theory) adds one lower cost constraint and $r$ constraints cutting off the top layer, each with a different private witness. This gives a minimally infeasible integer system of size $m+1+r$ on the truncated count simplex. Thus $m+1+r\le2^d$ by [Doignon's theorem](https://doi.org/10.1007/BF01949705). The resemblance to the known number $c(\mathbb Z^{d-1},1)=2^d-2$ in [Averkov et al., Theorem 5](https://arxiv.org/pdf/1602.07839#page=3) is real. The problems differ already at $d=3$, where $H$ reaches five and that parameter is six.

**Matching lower bound.** For each $d\ge4$, $N\ge9d+20$, $1\le r\le d$, [the original construction](FRONTIER.md) attains
$$
                m=2^d-1-r
$$
with exactly $r$ independent winning counts at $N+1$. Nonnegative integer scores strictly order all labels on every nonempty word through $N+1$. All prefixes are convex geometries, just one nontrivial implication remains at $N$, and there are none at $N+1$. Each parameter choice may use a different table. The threshold is sufficient. Its optimality is open here. The [four-probe result](FOUR-PROBES.md) reaches 14 at $N=29$ and throughout $N\ge38$, with strict decreases $12\to11$ from budgets three to four and $13\to12$ from seven to eight. Some exclusions are computational.

The [uniform asymptotic](FINITE-UNIFORM.md) $H(d,N)\sim\sum_{j=1}^{\min(d,N)}\binom dj$ as $d$ grows also requires lower constructions. Counting parities gives the upper estimate alone. The Gaussian central window then follows from binomial asymptotics.

**Pyramids.** Using the tight comparisons on the **signed** lattice before the tie-breaking step yields a [separate extremal theorem](PYRAMIDS.md). For $d\ge4$ the maximum facet count of a maximal lattice-free pyramid with integral apex and relative-interior base lattice points of affine dimension $r-1$ is $2^d-r$. The construction has exactly $r$ such points and any prescribed primitive height $T\ge9d+21$. Only the apex is required integral. [Lovász's facet condition as proved by Averkov](https://arxiv.org/pdf/1110.1014#page=1) supplies maximality. The earlier [three-dimensional pyramid $M_9$](https://arxiv.org/pdf/1010.1077#page=3) already yields a small full-rank equality case. [Averkov and Basu, Theorem 6.3](https://arxiv.org/pdf/1404.7421#page=23) require the additional unique-lifting property. I found no general earlier sharpness result covering the parameters above.

## 6. Nearby numerical results and limits of the comparison

The following concern recovering **numerical profiles** from measurements. A convex geometry alone does not specify the coordinates, margins, ties or facet arithmetic.

| Part of the notes | Existing result or immediate reduction | What is more specific to these notes |
|---|---|---|
| [Feasibility with at most $k$ profiles](DECODER.md) | At each direction $p/\lVert p\rVert_1$ put height $-H(p)/\lVert p\rVert_1$. The height must be the minimum of at most $k$ affine functions on the simplex. This is [Develin's tropical secant criterion, Theorem 2.1](https://arxiv.org/pdf/math/0405115#page=2). At budget two the deficits $H(e_i)+H(e_j)-H(e_i+e_j)$ are a symmetric min-plus sum of rank-one terms, as in [Cartwright and Chan](https://arxiv.org/pdf/0912.1411#page=5). | Which profiles occur in **every** feasible basis, how ties affect uniqueness, and the sharp time comparison below. |
| [Individual certificates](CERTIFICATES.md) | The $2d-1$ count follows by slicing the direction cone and applying the [Steinitz interior-point bound](https://arxiv.org/pdf/2212.04308#page=1) in dimension $d-1$, plus the target measurement. | Disjoint pair sums suffice to get $d+1$ entries. A word-length increase approaching a factor of two can be necessary. |
| [Simultaneous measurements](SIMULTANEOUS.md) | Active rank is a standard ingredient of [tropical dimension arguments](https://arxiv.org/pdf/math/0605345#page=4) and [support-function reconstruction](https://arxiv.org/pdf/2201.03419#page=12). | At capacity $k$, for $d\ge2$, the exact number is $kd+\min_U(\lvert U\rvert+t-\sum_i r_i)$, where $U$ consists of tie words, $r_i$ is the rank of those active at $i$, and $t$ counts the positive ranks. |
| [Adaptive search](DISCOVERY.md) | [Dobkin, Edelsbrunner and Yap, Theorem 7](https://pub.ista.ac.at/~edels/Papers/1990-01-ProbingConvexPolytopes.pdf#page=6) already give $f+k$ through $f+(d+2)k$ for hyperplane probes on bounded polytopes in $d\ge3$. See also [Audet and Hare, Theorem 4.2](https://arxiv.org/pdf/1609.02928#page=14). | Here directions are nonnegative integer words, profiles are nonnegative rational, the hull is downward unbounded, and the $f+2dk-1$ transcript certifies the answer without a prior size bound. There is no general improvement of the older query count claimed. |

For a true irredundant basis of size $k$, let $R$ be the first prefix at which each profile wins strictly somewhere and all words on which it maximizes, including ties, span $\mathbb R^d$ for that profile. The [bounded-capacity decoder](DECODER.md) gives $R\le N_k\le2R$, sharply. With one spare slot, every outside candidate remaining in the measured polyhedron can instead be added. [Facet directions and rationality](BOUNDS.md) become decisive. These are useful restricted claims. The priority search on numerical inversion is less conclusive than the comparison on convex geometries.

## 7. What was checked and what is still uncertain

The review started with the claims in the Graviterra collection, then compared definitions and proof steps with original papers, preprints and surveys. It covered the following search families.

* Convex geometries, antimatroids, copoints, generalized convex shellings, separability, kernel mappings, affine point configurations, free complexes, stem clutters and the Japanese term 核付アフィン点配置.
* Order types, stretchability, sign realizability, neural codes, nerves of halfspaces, realization spaces, positive circuits, monotone separation, nonnegative rank and auxiliary point counts.
* Secant complexes, antimatroid operations, cancellation, acyclic orientations, directed path counts, discrete and quantitative Helly numbers, multidimensional Farey points, maximal lattice-free pyramids, tropical rank support probing, ill-conditioned matrices and patience of matrix games.

The first pass used all three available agents and a separate lead review. Follow-up passes tested the reductions and sharp examples against the strongest nearby results. These are internal reviews by AI agents. They should not be presented as independent expert refereeing.

The search has two material limitations. First, a result phrased as a statement about another representation can be hard to find by name. In particular [Hachimori's list of talks](https://www.sk.tsukuba.ac.jp/~hachi/talk.html) records two 2007 presentations with Florent Domenach on generalized shellings and kernel mappings. The [Sendai programme, 3 April, p. 1](https://www.dais.is.tohoku.ac.jp/~hj07/timetable.pdf#page=1) confirms the first talk. The [conference page](http://www.dais.is.tohoku.ac.jp/~hj07/) says that the extended abstracts went into a proceedings volume distributed to participants. I could not locate their abstract. Neither author appears in the [index of the revised selected Kyoto papers](https://dblp.org/db/conf/jcdcg/kyotocdcg2007.html). This leaves the mathematical content of both talks unverified. Second, the search was focused on the convex geometry results. It does not adjudicate priority of every lemma in the surrounding work on filtrations, probability laws, subspaces or arithmetic. No author contact, submission or publication was made.

**Proof status.** The [isolated Lean evidence](lean/README.md) records seventeen modules and seven replays, including classification, least generators, the cover theorem, formal transpose statements, upper bounds, conditional descent and a concrete four-dimensional example. The general sharp lower construction and the shelling, separation, topology, factorization and three-level results above are written proofs. This audit checked the exported source hashes against the existing replay records. It did not start a new Lean build.

**Finite evidence.** The [new exact check](checks/shellings.py) tests the shared auxiliary construction on all 485 labelled convex geometries on four elements in all 16 ordered splits. It checks 65,252 planar grid configurations and 228,248 replacements, and compares the eight-label example with its separated lift on all 256 subsets. The same script verifies 4,200 full-size stem certificates across 39 dimensions. [Six three-level tables](checks/ternary.log) were checked by integer matrix multiplication, including all individual rival exposures. With twenty probes the same single implication holds from budget 178,352,553 through 1,950,871,453,695. The next copy eliminates it. The [instructions](checks/README.md) and [counts](checks/shellings.log) are included. Finite verification supplements the proofs.

**Recommendation.** For a paper on convex geometries, lead with the simultaneous separation cost and the fixed-dimensional recognition and space results. Give the history theorem its own statement about independent composition. Present the rank construction as a discrete geometry result, where its sharpness conditions can be compared directly with the classical upper bound. The classification is the introduction that explains why these three questions arose.
