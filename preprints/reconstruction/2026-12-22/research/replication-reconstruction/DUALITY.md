# Transposing the experiment preserves a homotopy type

**Graviterra** · Independent composition

[Probe counts](PROBES.md) · [A misleading finite prefix](PLATEAU.md) · [One possible dependent point](ONE-ROOT.md)

Fix a candidate $z$. Consider all families $A$ of other labels for which $z$ is **still visible**, meaning $z\notin C(A)$. Every subfamily of such a family also qualifies. Thus
$$
 K_z(C)=\{A\subseteq X\setminus\{z\}:z\notin C(A)\}
$$
is a simplicial complex. Its minimal nonfaces are exactly the minimal premises generating $z$. We will call this the avoidance complex at $z$.

For a finite score matrix with $d$ probes, this complex can have many vertices and exponentially many maximal faces. Nevertheless **it has the homotopy type of a complex on at most $d$ vertices**. The statement holds for every induced subcomplex as well. This places limits on which closures are possible with a given number of tests even at unlimited depth.

## 1. The transpose theorem

The [prior work audit](PRIORITY.md#4-earlier-results-specific-to-independent-composition) gives another short derivation of the unfiltered homotopy equivalence from the nerve lemma, minimax and [Adiprasito and Björner, Proposition A.2.1, version 1](https://arxiv.org/pdf/1401.7301v1#page=20).

Let $V$ be any real $m\times d$ matrix with $m,d\ge1$. Write $P_j$ for the probability simplex on $j$ indices. Define
$$
 K(V)=\left\{I\subseteq[m]:\exists w\in P_d,\ (Vw)_i<0\text{ for all }i\in I\right\}.
$$
Rows can be rivals and columns can be primitive tests. At a chosen root $z$ use $V_{ij}=f_j(i)-f_j(z)$. A strict witness $w$ can be approximated by rational frequencies and converted to a word. Thus $K(V)=K_z(C_\infty^f)$. Conversely $K(V^{\mathsf T})$ records sets of probes on which **one common mixture of rivals** scores strictly below $z$.

**Transpose theorem.** For every $V$,
$$
 \boxed{|K(V)|\simeq |K(V^{\mathsf T})|.} \tag{1}
$$
Vertical bars denote geometric realization. No general-position hypothesis is needed.

**Proof.** The following open set, relative to a product of simplices, links the two sides.
$$
 Z=\{(p,w)\in P_m\times P_d:p^{\mathsf T}Vw<0\}.
$$
Write $U$ for its projection to $P_m$. The projection $Z\to U$ is a homotopy equivalence. In fact a continuous choice of $w$ is
$$
 w(p)=\frac{(-V^{\mathsf T}p)_+}{\|(-V^{\mathsf T}p)_+\|_1},
$$
where $a_+$ is the coordinatewise positive part. The denominator is positive on $U$. Interpolate each fiber linearly to this choice. The strict inequality persists.

Regard $|K(V)|$ as the subset of $P_m$ whose supports are faces of $K(V)$. It lies in $U$. A map $U\to |K(V)|$ is
$$
 r_i(p)=\frac{p_i\, (-(Vw(p))_i)_+}
 {\sum_j p_j\, (-(Vw(p))_j)_+}.
$$
Again the denominator is positive. All indices retained are strictly negative on the **same** $w(p)$. Interpolate linearly from $p$ to $r(p)$. The path stays in $U$ since $w(p)$ certifies both endpoints. If $p$ already belongs to $|K(V)|$, no new support index appears, so the path stays in that complex. The inclusion $|K(V)|\hookrightarrow U$ is therefore a homotopy equivalence. Swap the factors of $Z$ to get the other side. If $Z$ is empty both realizations are empty. ∎

**Margins are preserved too.** Replace $V$ by $V+\tau\mathbf1\mathbf1^{\mathsf T}$. Faces now require a per-copy winning margin strictly above $\tau$. The proof gives a sequence of inclusions and projections
$$
 |K(V_\tau)|\hookrightarrow U_\tau
 \longleftarrow Z_\tau\longrightarrow U'_\tau
 \hookleftarrow |K(V_\tau^{\mathsf T})|.
$$
These arrows commute with inclusions as the threshold decreases. They induce isomorphisms on homology at every threshold that respect the maps between thresholds. Thus transposition also preserves the persistent homology of this margin filtration. This statement uses all real frequencies, equivalently all rational ones for strict tests. A bound on denominators changes the result, as the [finite-prefix example](PLATEAU.md) demonstrates.

## 2. A lower bound read directly from the closure

For any finite convex geometry $C$ with $p_\infty(C)\le d$, any candidate $z$, any subset $Y$ of the other labels, any field of coefficients, and $j\ge0$,
$$
 \boxed{\displaystyle
 \widetilde\beta_j\big(K_z(C)|_Y\big)\le {d-1\choose j+1}.} \tag{2}
$$
Here $\widetilde\beta_j$ is the dimension of reduced homology in degree $j$, and a binomial coefficient is zero above the top index. In particular $\widetilde\beta_0$ counts the number of components minus one for a nonempty complex. The first Betti number counts independent one-dimensional cycles modulo boundaries.

Indeed restrict $V$ to the rows in $Y$ and transpose. The case of no rows has zero Betti numbers in the indicated degrees. Every complex on at most $d$ vertices lies in the full simplex on $d$ vertices. Its reduced $j$-cycles form a subspace of the reduced $j$-cycles of that simplex, and its homology is a quotient of that subspace. The latter cycle space of the simplex has basis the boundaries of all $(j+1)$-simplices containing a fixed vertex. Independence follows from the opposite faces. Spanning follows by coning a cycle to that vertex. The count is the right side of (2). We used just [homotopy invariance and the agreement of simplicial and singular homology](https://pi.math.cornell.edu/~hatcher/AT/AT..pdf#page=119). By [robust realization](PROBES.md#2-no-advantage-from-irrational-scores-or-impossible-outcomes) allowing impossible entries does not change the bound.

Two simple consequences follow.

* A minimal implication with $q\ge2$ premises gives the boundary of a $(q-1)$-simplex on that restriction, so $d\ge q$. This is also the Helly bound on strict winning regions in $P_d$.
* If a restriction has the homotopy type of a sphere of dimension $r-1$, then $d\ge r+1$. This can be much stronger than bounding the size of each premise separately.

## 3. A sharp obstruction with only one possible dependent point

Take $m\ge2$ leaves and one root $z$. For $1\le r<m$, let $z$ enter exactly from sets containing at least $r+1$ leaves. All leaves are free, meaning they never enter a closure unless already present. This is a convex geometry since at most one missing label can enter. Here
$$
 \boxed{\displaystyle p_\infty=m,\qquad p_1={m\choose r}.} \tag{3}
$$
The avoidance complex is the complete $(r-1)$-skeleton of a simplex on $m$ vertices. Its reduced $(r-1)$-cycle space is that of the full simplex and there are no $r$-boundaries. Thus
$$
 \widetilde\beta_{r-1}={m-1\choose r}.
$$
Inequality (2) forces $d\ge m$. This remains true for $r=1$, when every pair of leaves generates the root.

For an explicit realization give $z$ zero scores and give leaf $i$ the score vector
$$
 f(i)=\frac1{r+1}\mathbf1-e_i .
$$
A normalized word frequency $w$ makes $z$ beat a set of leaves exactly when $w_i>1/(r+1)$ for each of them. This holds for a set of size at most $r$ by using its uniform distribution, with the empty set automatic. It is impossible on $r+1$ leaves. Each leaf $i$ is a strict winner against all others at the uniform distribution on the other $m-1$ indices. This gives a cutoff at most $m-1$.

At one copy, the $r$-subsets are all copoints at $z$. Each leaf $i$ also has the copoint consisting of all labels except $i$. These latter $m$ copoints can be paired injectively with $r$-subsets missing the specified leaf. For example, list the leaves cyclically and take the next $r$ leaves after each $i$. Each pair is a chain, and the remaining $r$-subsets use one chain each. The [chain formula](PROBES.md#4-what-happens-at-one-copy) gives the other equality in (3). ∎

## 4. Independent blocks

Let the leaves fall into $m$ blocks of sizes $q_i\ge2$. A set generates $z$ exactly when some entire block is present. The avoidance complex is the join of the boundaries of the block simplices. Hence it is a sphere of dimension
$$
 \sum_{i=1}^m(q_i-1)-1.
$$
Indeed each boundary is a sphere by radial projection from its barycenter. The join of two spheres is a sphere via $(u,v,t)\mapsto (\sqrt t\,u,\sqrt{1-t}\,v)$ with the unused coordinate forgotten at each endpoint. Formula (2) gives
$$
 p_\infty\ge 1+\sum_i(q_i-1).
$$
The same lower bound follows from [Hachimori, Theorem 2.4](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1349-15.pdf#page=10) on the largest stem sizes of different components, applied through the [simplex-facet representation](PROBES.md#3-the-simplex-characterization). The [matching construction](ONE-ROOT.md) attains equality. The [block calculation](BLOCK-CHECKS.md) also gives a proof of the lower bound using only linear separation.

For $m$ pairs this is an especially simple diagnostic. The largest premise has size two. The root avoidance complex is the boundary of the $m$-dimensional cross-polytope, and it forces $m+1$ probes. For three pairs, every missing face of smallest size is an edge, yet the visible families fit together into the boundary of an octahedron. The independent constraints between different pairs are what make the dimension grow.

## 5. Scope

Homotopy type alone cannot determine the probe count. For example, add a free extra leaf to the block example that belongs to no premise. The whole avoidance complex becomes a cone, hence contractible, while restriction to the original leaves still forces the same lower bound. This explains the need to retain the induced subcomplexes in (2).

Even all these Betti number tests are incomplete. On $m$ leaves the right side of (2) with $d=m$ always suffices numerically. [Counting realizable signatures](ONE-ROOT.md) shows that some one-root geometries require exponentially many probes.

## 6. Formal and quantitative versions

[The Lean theorem](lean/README.md) `Replication.Dual.word_transpose` constructs a homotopy equivalence for the realizations defined by nonempty integer words. For a probability direction with $(Vw)_i\le-\gamma<0$ on a nonempty target, the verified floor estimate shows that $c_j=\lfloor N w_j\rfloor$ works as soon as $N>\max_i\sum_j |V_{ij}|/\gamma$ over the target rows. Then $\sum_j c_j\le N$ and strict negativity ensures the word is nonempty. A [sharp range estimate](MARGINS.md) improves the error by rounding to a full $N$ slots and bounds the ranks that can persist between two finite-budget margin thresholds.
