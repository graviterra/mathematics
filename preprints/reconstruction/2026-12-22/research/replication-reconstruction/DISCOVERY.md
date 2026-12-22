# Finding the basis without knowing it

**Graviterra** · Independent composition

[Guide](CONVEXITY.md) · [Certificates](MEASUREMENTS.md) · [Facet counts](FACET-COUNTS.md) · [Decoding a prefix](DECODER.md)

A certificate can use the answer to choose its directions. Here the experimenter knows only $d$ and can request the value
$$
 H(p)=\max_{a\in A}p\cdot a
 \quad(p\in\mathbb Z_{\ge0}^d\setminus\{0\})
$$
from a hidden finite nonempty family. One request returns one exact number. We may equivalently request a nonzero nonnegative rational direction by clearing its denominator and rescaling the answer. All counts below concern the **number of queries**. Word lengths, numerical precision and computation between queries are separate resources.

## 1. Uniform query bound for nonnegative rational profiles

**Theorem.** For nonnegative rational profiles there is a deterministic procedure finding the exact irredundant basis without knowing its size, any coordinates, or any denominator bound. Let $k$ be the true basis size, and $f$ the number of facets of its downward hull $P$. For $d\ge2$ it uses at most
$$
 \boxed{f+2dk-1}
$$
queries. The terminal transcript certifies the answer even among unrestricted finite lists of real profiles. In dimension one use one query.

In fact the proof needs only known coordinate lower bounds and rational normal rays for the downward hull of **every nonempty subset of the basis**, with an exact way to obtain the primitive integer normals from recovered coordinates. Translate by a known lower bound before starting. The argument below uses the hidden basis as the true list, since deleting other profiles preserves every observation.

### 1.1. Extracting profiles from a strict violation

Query $H(\mathbf 1)$ once and set $B=1+H(\mathbf 1)$. Each individual score lies in $[0,B)$. The following operation starts with a queried nonzero direction $p$ and allowance $g>0$. It finds one or more new profiles inside
$$
 L(p,g)=\{x\in A:\ell_p(x)<g\},\qquad \ell_p(x)=H(p)-p\cdot x.
$$
These sets are used in the proof. The procedure does not know their members. We always have every maximizer at $p$ inside $L(p,g)$.

Keep an independent list of measured directions, initially just $p$. Maintain $p$ as a strictly positive combination of the list, with the same combination giving its reported value. Thus its winners solve every equation on the list. At rank $d$, solve the linear system and return the forced profile. The equality at the center is exactly the [single-point certificate](CERTIFICATES.md#3-reading-the-numbers).

Below rank $d$, select a coordinate vector $e_j$ outside the span of the list. Choose a positive rational $t$ with $tB<g/2$. Request two numbers,
$$
 H(b),\quad H(u),\qquad b=p+t e_j,\qquad u=(p+b)/2.
$$
Put $\delta=H(p)+H(b)-2H(u)\ge0$. For every true profile $x$,
$$
 \ell_b(x)\ge \ell_p(x)-tB,\qquad
 \ell_p(x)+\ell_b(x)\ge\delta .
$$
The first follows from $H(b)\ge H(p)$ and $x_j<B$. The second follows from the maximum at $u$.

* If $\delta=0$, append $b$ to the list and replace $(p,g)$ by $(u,g/2)$. Rank increases by one. The required equality propagates by averaging, and $\ell_u=(\ell_p+\ell_b)/2$ ensures $L(u,g/2)\subseteq L(p,g)$.
* If $\delta>0$, put $h=\min(g/2,\delta/2)$. Continue two searches. Keep the old list at $(p,h)$ and start a new list consisting of $b$ at $(b,h)$. The two new sets of possible winners are nonempty and contained in $L(p,g)$. They are disjoint, since membership in both would force $\ell_p+\ell_b<\delta$.

The second case is what pays for unsuccessful tests. Both searches are guaranteed to return different profiles. Each split creates disjoint nonempty subsets of a finite set. Between splits the rank increases at each step. A search returning $l$ distinct profiles has exactly $l-1$ splits and $(d-1)l$ successful rank increases, since each split keeps one list and creates just one new rank-one list. Its extra cost after the initial direction is therefore $2dl-2$ queries.

### 1.2. Discovering missing parts of the hull

Use the extraction procedure first at $\mathbf1$ with allowance one. Let $S$ be the nonempty set of profiles returned so far. Construct $P_S=\operatorname{conv}(S)-\mathbb R_{\ge0}^d$. Test its facet normals, reusing the values of previously tested directions. A strict violation
$$
 H(p)>H_S(p)=\max_{a\in S}p\cdot a
$$
starts a new extraction at $p$ with allowance $g=H(p)-H_S(p)$. No member of $S$ belongs to $L(p,g)$. Add the returned profiles to $S$ and rebuild the hull. If no facet is violated, all true profiles lie in $P_S$. The process stops with the true basis.

A confirmed facet persists. It contains a $(d-1)$-dimensional face of the current hull and supports the true hull. The same face or a larger one of the same dimension occurs at every later step. Thus there are at most $f$ distinct successful facet checks, and no initial knowledge of $f$ is needed. For $s$ extraction searches, the initial all-ones query and the strict violations use at most $s$ queries in total. The searches return $k$ different profiles at an additional cost $2dk-2s$. Together this is at most $f+2dk-s\le f+2dk-1$.

Finally every returned profile has a positive-combination certificate valid against arbitrary finite competitors. Every facet of the final hull is confirmed. Together these witnesses certify presence of all vertices and exclusion of all outsiders. ∎

## 2. How close is this to optimal?

Assume $d\ge2$ throughout Sections 2–4. For a strictly positive rational basis and a strategy that has no capacity bound, the [facet and vertex lower bound](MEASUREMENTS.md#2-a-spare-profile-forces-a-facet-test) of $f+k$ remains valid even if all competing profiles must be strictly positive rational vectors. Indeed, each facet has a positive rational point in its relative interior. Start with a positive vertex on it and move a small rational fraction of the way toward a rational relative interior point. If the facet normal is missing, a small rational outward step violates just that facet while preserving the panel. If a vertex lacks a full-support strict exposure, use small rational downward steps from it for the substitutions. Either way a different allowed family follows the same transcript. This applies also to adaptive procedures because reproducing a transcript reproduces every future query up to the stopping decision.

Let $Q_d(k)$ be the worst-case query count of a strategy optimized for size $k$ on nonnegative rational bases of size $k$ when that strategy must be correct for **all** finite nonempty sizes. More formally, take the infimum over such strategies of the supremum on size $k$. By the [compactification theorem](FACET-COUNTS.md#3-compactifying-the-downward-hull), writing $F_d(n)$ for the facet count of a cyclic $d$-polytope on $n$ vertices,
$$
 k+F_d(k+d)-1\le Q_d(k)\le 2dk+F_d(k+d)-2 .
$$
For fixed $d=2,3$ this is linear in $k$. For every fixed $d\ge4$ the lower and upper bounds have the **same leading term**, and $Q_d(k)\sim F_d(k+d)$. In particular $Q_4(k)\sim k^2/2$. This is a consequence of the number of facets that need to be checked when the true number of profiles is unknown.

### An improvement when the dimension is large

There is a useful variation for the rank increases of Section 1. Use a block size $b\ge1$. At a current independent list of rank $t<d$, take $h=\min(b,d-t)$ coordinate vectors extending its span, and query all
$$
 b_j=p+\epsilon e_{i_j}\quad(1\le j\le h),\qquad
 p_h=\frac{p+b_1+\cdots+b_h}{h+1},
$$
where $\epsilon>0$ is rational and $\epsilon B<g/4$. Write $p_0=p$ and define intermediate $p_j$ by the same formula with $j$ in place of $h$. Equality in the maximum for $p_j$ means that all of $p,b_1,\ldots,b_j$ have a common winner. Thus the successful prefixes form an initial interval.

On full success append the block and move to $p_h$. On failure locate the first failed index $j$ by binary search with at most $\lceil\log_2 b\rceil$ extra queries. The tests establish strict incompatibility of $p_{j-1}$ and $b_j$,
$$
 \delta=j H(p_{j-1})+H(b_j)-(j+1)H(p_j)>0 .
$$
Append the first $j-1$ directions to the old list, with new center $p_{j-1}$, and start a fresh single-direction list at $b_j$. Discard the later probes. In both cases the next allowances can be at most $g/2$ since all tested directions lie within $\epsilon$ of $p$ in $\ell_1$, with nonnegative increments. After a split also bound both allowances by $\delta/(j+1)$. The disjointness and containment proof applies with the displayed weights.

The $(d-1)k$ successful rank increments use that many direction queries. The number of successful blocks is at most $(d-1)k/b+k$, since a short final block ends a list. There are at most $k-1$ unsuccessful blocks, each costing at most $b+1+\lceil\log_2 b\rceil$ additional queries, including its discarded probes. With the initial and facet queries, taking $b=\lceil\sqrt d\rceil$ gives at most
$$
 \boxed{f+dk+O(k\sqrt d)}
$$
with an absolute constant. For example the explicit bound
$f+dk+(d-1)k/b+k+(k-1)(b+1+\lceil\log_2 b\rceil)$ follows by bounding the number of initial calls by $k$. These algorithms require exact comparisons and do not limit the denominators of the directions.

## 3. When no uniform search bound exists

**An irrational switch.** Even with profiles strictly inside the unit box, no uniform finite query bound exists for all real bases of exactly $k\ge3$ members in dimension $d\ge2$. This remains true when the *final* downward hull is promised to have rational facet rays.

In two probes take $(1,0),(0,\sqrt2)$, uniformly scaled and translated into the open box. At frequency $(t,1-t)$ their lines meet at irrational $t_0$. Join a point on the left line at rational $t_-<t_0$ to a point on the right line at rational $t_+>t_0$ by a new affine line. The line wins strictly inside $(t_-,t_+)$ and loses outside the closed interval. Both new switches are rational. For close enough endpoints the new profile is still inside the box, since the slope lies between the original slopes and the extension approaches a convex interpolation of the original lines at the switch.

Answer adaptive queries as the original pair. Every finite transcript allows arbitrarily many distinct third lines as above, since no queried rational frequency equals $t_0$. A procedure promised exactly three profiles cannot stop there. For any proposed worst-case bound, follow the pair up to that bound and choose two compatible triples.

For a prescribed larger $k$, start with $k-1$ affine pieces, one irrational switch and all other switches rational. Choose $k-2$ interior switch positions in increasing order, choose strictly increasing slopes, and adjust intercepts consecutively for agreement at each switch. The maximum gives the prescribed chain. A small positive rescaling and translation makes the profiles interior. Insert the new line at the irrational switch as above. In dimension $d>2$ append identical interior coordinates to every profile. The downward hull becomes the product with extra downward intervals. All final facet rays are rational. Words using only extra coordinates give identical answers for every completion.

Partial hulls in this example may have irrational facet rays. The true coefficients can be irrational. This explains the need for a hypothesis on intermediate hulls for the uniform argument of Section 1. With a promise of exactly $k$ profiles one can still halt on each instance by the [finite decoder](DECODER.md#3-no-spare-profiles-a-sharp-doubling-theorem).

**No common lower bound.** Already for two arbitrary signed rational profiles no uniform count exists. Answer zero on words using any letter besides the first and $p_1$ on pure first words. Every finite transcript is consistent with the pair of zero and $(1,-M,\ldots,-M)$ for all sufficiently large integers $M$. Such pairs have different future observations. Mere rationality without a lower bound does not suffice.

**Nonadaptive panels.** A fixed finite panel cannot handle even two unknown positive rational profiles. Use a constant profile and a second one slightly better in coordinate one but worse by a fixed amount everywhere else. Choose the advantage small enough that every tested mixed word favors the constant profile. The other coordinates of the second profile can still vary, and hence so can future maxima.

## 4. Unknown size and real profiles

For unrestricted finite real competitors, no algorithm returning a definite answer after finitely many queries can be correct on the whole class and terminate at a basis with an irrational facet ray. One extra profile could still be added. The same obstruction works inside the strictly positive orthant at a strictly positive basis. If all final facet rays are rational, enumerating larger prefixes and checking the [finite decoder](DECODER.md#1-exactly-which-profiles-are-forced-by-a-given-prefix) eventually supplies a stopping certificate, assuming exact arithmetic.

Alternatively run the discovery procedure with known lower bounds. If a current facet cannot be tested exactly, enumerate rational directions seeking a violation. A strict enlargement of the hull yields an open set of violations. Under the final rational-facet promise, such an enlargement must exist while this problem persists. At a hull with rational rays only, test the facets directly. This gives instance-dependent termination with exact recognition of rational normal rays. Prefix enumeration avoids assuming such recognition.

When the unknown basis is promised to be an incomparable pair, [the pair algorithm](ADAPTIVE-PAIR.md) gives a much tighter count and a matching lower bound within one query, with exact equality in two dimensions.

## 5. Replaying the search with integer words

The [exact implementation](checks/discover.py) uses only Python's standard library. Its two inputs are the number of probes and a function giving one exact maximum. The reference family, the number of hidden vertices and a score grid are never passed to the decoder. The [log](checks/discover.log) gives the query counts separately from the maximum word lengths.

* The opening five-label example, translated by adding three to every score, is recovered from 33 queries. The hull has eleven facets.
* The [four-probe, fourteen-rival experiment](checks/four-probes-fourteen.json) has fifteen profiles. The procedure recovers all fifteen in 173 queries, below the bound of 191. The longest word used has length **55,419**, even though the first word exposing the root has length 30. The procedure optimizes neither maximum length nor computation time.
* The self-check also recovers the basis on all 273 nonempty binary families in dimensions one through three. Here the correct answer is available independently. A binary point survives precisely when it is coordinatewise maximal. Its support exposes it against every other point, except that the all-zero singleton can use any word.

**Integer scaling.** At a center $p$ choose $M=1+\lfloor 2B/g\rfloor$, query $b=Mp+e_j$ and $u=Mp+b$. The test is now $\delta=M H(p)+H(b)-H(u)$. On equality set the new allowance to $Mg$, since $\ell_u=M\ell_p+\ell_b$. Recover coordinate $j$ from $H(b)-MH(p)$ for a common winner. Retaining one nonzero coordinate of the original seed as a pivot allows all other axes to be used successively. The seed equation supplies the final coordinate.

On strict failure the old branch has allowance $\min(g,\delta/(2M))$ and the new branch has allowance $\min(Mg-B,\delta/2)$. Indeed $\ell_b\ge M\ell_p-B$, while $M\ell_p+\ell_b\ge\delta$. This gives exactly the same containment and disjointness invariants as the rational version.

**Checking a transcript.** For each returned profile, the verifier checks $d$ independent measured directions, their positive integer combination and the equality of the corresponding maxima. It also checks the entire list against every measurement and requires the primitive facet directions to occur. For a facet with support $J$ of size $t$, the downward rays outside $J$ provide $d-t$ dimensions. Projecting the exposed vertices onto $J$ must give affine dimension $t-1$. Enumerate $t$ such points and take signed minors of their differences to get the primitive normal. Conversely any resulting positive normal on $J$ supporting the whole list gives a facet by the same dimension count. Enumeration is expensive for large $d$ or $k$.

These checks verify the mathematical implications of the recorded exact answers. A verifier given only a transcript cannot check whether a measuring device supplied those answers honestly.
