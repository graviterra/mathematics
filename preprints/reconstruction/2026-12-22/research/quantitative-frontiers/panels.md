# How much does a longer measurement buy?

**Graviterra** · Quantitative convex geometry

A family $A$ is a nonempty finite set of profiles in $[0,B]^d$. A measurement is a nonzero vector $p\ge0$ and returns
$$
 H_A(p)=\max_{x\in A}p\cdot x .
$$
An integer vector is a word of length $\|p\|_1$. Recovery means finding the entire unordered set of profiles. Put
$$
 d\ge2,\quad 0<g<B,\quad R=B/g,\quad c=\lceil R\rceil .
$$
Each of the following two promises includes all singletons.

* **Private coordinates.** Every $x$ has some coordinate $i$ with $x_i\ge y_i+g$ for all other $y$.
* **Private frequencies.** Every $x$ has some $q\ge0$ with $\sum q_i=1$ and $q\cdot(x-y)\ge g$ for all other $y$.

Only the first promise forces at most $d$ profiles. For two incomparable profiles with the prescribed lead the promises coincide. In all upper bounds the panel need not know the winning coordinates or frequencies. Computation between queries and the precision of exact real answers are free.

## 1. Results at a glance

A fixed panel must handle $e$ erased positions and $b$ arbitrary corruptions. Set $t=e+2b$, $a=t+1$. This is equivalent to injectivity after deleting any $t$ positions. Indeed two clean lists must differ in at least $a$ places. Otherwise one can erase up to $e$ differing places and partition the rest into two sets of at most $b$ each, assigning different clean answers on the two sets.

**Theorem 1.** For private coordinates, the minimum fixed-panel size over all lengths is
$$
                         \boxed{d(d+t)} .
$$
This holds both for pairs alone and for the whole class of unknown size. The lower bound allows real nonnegative directions. Integer words achieve it.

**Theorem 2.** Let $N(L)$ be the minimum number with integer length cap $L$. The shortest possible cap is $c+1$. Throughout the range $c+1\le L<2(R+1)$, put $r=L-c$. For pairs and for the whole private-coordinate class alike,
$$
 \boxed{\displaystyle
 N(L)=d\left((d-1)a+
 \max\{0,\ a-(d-1)(a-\lceil a/r\rceil)\}\right).}                 \tag{1}
$$
At $L=c+1$ this is $d^2a$, the earlier pair-panel bound. At just one extra letter, whenever $d\ge4$ and $t\ge1$, it drops to $d(d-1)a$. For $d=2$ there is an exact formula at every cap in Section 3.

**Theorem 3.** The least cap supporting the exact count $d(d+t)$ satisfies
$$
 L_{\rm opt}\asymp_d
 \max\left\{\big((d+t)R\big)^{(d-1)/d},\
 R(d+t)^{(d-2)/(d-1)}\right\}.                                  \tag{2}
$$
The two terms cross at $d+t=R^{d-1}$. The notation $\asymp_d$ permits constants depending only on $d$. Section 5 gives the order of the excess over $dt$ at every cap.

**Theorem 4.** For private frequencies and at most $m\ge2$ profiles, set $s=\min(d,m-1)$. For $R\ge 32s^2$ the optimal number of fixed measurements is
$$
         \asymp_s (d+t)\binom ds R^{s-1}.                        \tag{3}
$$
Even when $t=0$, allowing a third profile changes the exponent of $R$ from zero to one. The proof also gives clean recovery with maximum word length $O(sR)$. The lower bound permits real directions.

**Theorem 5.** Under the private-frequency promise an adaptive procedure with no size bound recovers all $k$ profiles using exact answers to at most
$$
             F_d(k+d)-1+O_\eta(dk)
$$
integer queries. Here $F_d(n)$ counts the facets of the cyclic $d$-polytope on $n$ vertices. For any fixed $\eta>0$ the maximum length is $O_\eta(d R k^{1+\log_2 3+\eta})$. Real profiles and irrational switching directions are allowed. The worst-case count is optimal up to absolute factors for each $d,k$ once $R$ is sufficiently large depending on them. Adaptive recovery here assumes clean answers.

These are written deductions. The earlier Graviterra pair-panel Lean proofs cover the shortest cap for pairs and related ingredients. They do not verify the extensions in this note.

## 2. The local necessity and decoding rules

For a fixed panel define its $i$th collection by
$$
 \mathcal P_i=\{p:p_i>0,\ p_i\ge R\sum_{j\ne i}p_j\}.
$$
Here and below a collection refers to the measured rows, retaining repeats. The collections are disjoint since $R>1$. Every profile private at $i$ wins on every row in this collection, with ties allowed.

**Local rank lower bound.** For pairs alone, each collection must span $\mathbb R^d$ after any $t$ deletions. To see it first delete those positions. Take $y_i=0$, $y_j=B$ otherwise. Vary $x_i$ in $(g,g+\epsilon)$ and the other coordinates in $(0,\epsilon)$. At the limit $\epsilon=0$ every row outside $\mathcal P_i$ strictly prefers $y$. Finiteness makes this persist on a small open box, where the pair still has the promised leads. Any nonzero common kernel vector inside the collection now gives an invisible perturbation of $x$. Thus each collection needs $d+t$ rows. This proves the lower bound in Theorem 1. Shorter words than $c+1$ cannot span even one collection.

**A decoder for measurements involving at most two coordinates.** Suppose the surviving collection at every $i$ includes, for each $j\ne i$, some row
$$
                    k e_i+e_j,\qquad k\ge R,
$$
possibly after rescaling. Also require either a pure row at $i$ or two distinct values of $k$ on some one such pair. These conditions suffice for the whole class.

Here is a uniqueness proof that also permits decoding by finite linear feasibility. Suppose $A,A'$ agree on the surviving readings. Write $h_i=\max_{x\in A}x_i$ and $h'_i$ similarly. If the two vectors differ, reverse the families if needed and take $i$ with $h'_i-h_i=\|h'-h\|_\infty=\Delta>0$. Choose $y\in A'$ attaining $h'_i$. For every $j\ne i$, a surviving row gives
$$
 k h'_i+y_j\le H_A(k e_i+e_j)\le k h_i+h_j,
 \qquad y_j\le h_j-k\Delta<h'_j .
$$
So $y$ must be private at $i$. A pure reading is impossible. A pair of readings with $k_2>k_1$ would have difference $(k_2-k_1)h'_i$, exceeding the maximum increase $(k_2-k_1)h_i$ on $A$. This proves $h'=h$.

Given $h$, form one residual row per $i$, with entry $h_i$ at $i$ and entries $H_A(k e_i+e_j)-k h_i$ elsewhere, using any surviving slope for each $j$. The row dominates any maximizer of coordinate $i$, and is exactly $x$ when $x$ is private there. Thus its distinct coordinatewise minimal rows recover the family. For a direct implementation without $h$, enumerate sizes up to $d$, private coordinates and assignments of each measurement to a maximizer. The box, lead constraints and reported maxima are linear conditions for each assignment. With damage, enumerate the ignored positions consistent with the error budget. Uniqueness makes any feasible answer correct.

## 3. Exact counts for short words

Under the cap in (1), every collected row is pure or has a single other entry equal to one. Indeed off-coordinate mass at least two would cost at least $2(R+1)$. The allowed slopes are $k=c,\ldots,L-1$.

At $i$ let $n_0$ count pure rows, $n_j$ count rows using $j\ne i$, and $M_j$ be the largest multiplicity among the $r$ slopes there. The exact conditions for spanning after any $t$ deletions are
$$
        n_j\ge a\quad (j\ne i),\qquad
        n_0+\sum_{j\ne i}(n_j-M_j)\ge a .                       \tag{4}
$$
One must keep every $j$ represented. If there is neither a pure row nor a pair of distinct slopes in one group, there are at most $d-1$ distinct directions. The cheapest way to enforce this failure costs the left side of the second inequality in (4). Conversely the two conditions give precisely the sufficient decoder conditions of Section 2 after any $t$ deletions.

Start with $a$ rows on each $j$, distributed evenly over the $r$ slopes. Their contribution to the second inequality is $(d-1)(a-\lceil a/r\rceil)$. Every additional row can increase the best possible contribution by at most one. Use pure rows to fill any deficit. This proves (1), simultaneously for all-private families and for pairs.

**Two coordinates at every cap.** Let $h$ count primitive integer vectors $(u,v)$ with $u>0,\ v\ge0,\ u\ge Rv,\ u+v\le L$. For $h\ge2$,
$$
                        N(L)=2\left\lceil\frac{ha}{h-1}\right\rceil.
$$
In each collection one must retain at least two different rays. With $n$ rows the largest multiplicity is at least $\lceil n/h\rceil$, achieved by equalizing their counts to within one. The condition $n-\lceil n/h\rceil\ge a$ gives the formula. Two distinct surviving rays recover the profile private at the given coordinate. A singleton yields the same recovered profile in both collections. For example, with $R=3$ and one arbitrary error the minima at lengths $4,5,6$ are respectively $12,10,8$.

## 4. Exact robust counts using longer words

Choose $n=d+t$ rows in each collection. We can require the stronger condition
$$
                 p_i>2R\sum_{j\ne i}p_j.
$$
This makes the private profile's lead on the normalized row exceed $g/3$. To compare two families $A,A'$ after $t$ deletions, discard their common profiles for the following accounting argument. A profile $x$ occurring only in $A$ has a private coordinate $i$. At $i$ it wins strictly against every common profile, hence every matching answer in $A'$ must come from a profile occurring only there. The same applies with the roles interchanged. Thus one unmatched side cannot be empty unless both are.

### The generic construction

For each configuration of at most $d$ named vertices and each choice of $d$ edge-disjoint spanning trees on them, assign distinct panel rows to the edges. Parallel edges are allowed. Require the labeled constraints
$$
                     p_{uv}\cdot(z_u-z_v)=0
$$
to force all the $d$-vectors $z_v$ equal. For two vertices this says in particular that any $d$ distinct row positions give independent vectors. All these requirements can be met at once. After fixing one vertex vector to zero, each matrix is square. Its determinant is a nonzero polynomial in the row entries, since assigning coordinate direction $j$ to every edge of tree $j$ suffices. The finite product remains a nonzero polynomial and cannot vanish throughout an open product of the required cones. Rational choices suffice, then clear denominators.

For fixed $d$ and bounded $t$ the cap can be $O_{d,t}(R)$. Let $D$ be the degree of the product. Take all rows of the form $K e_i+v$ with $v$ varying independently over $\{0,\ldots,D\}^d$ and $K=\lfloor 2R dD\rfloor+1$. Translation preserves nonvanishing of the polynomial, and successive one-variable interpolation proves nonvanishing at some grid point.

Suppose both unmatched families are nonempty. Choose one private coordinate per unmatched profile. They are distinct within each family. If two opposite profiles choose the same coordinate, at least $d$ surviving rows force them equal. Thus all chosen coordinates are distinct, and their number $V$ is at most $d$. Form a multigraph on these profiles. Each surviving reading in their chosen collections gives an edge joining the private profile to some maximizer on the other side. Each row position is used once. There are at least $V n-t\ge dV$ edges.

Take a vertex subset $W$ minimal among those of size at least two inducing at least $d(|W|-1)$ edges. For a partition into $h\ge2$ parts, the total internal edge count is at most $d(|W|-h)$ by minimality. At least $d(h-1)$ edges cross. The [Tutte–Nash-Williams theorem, in Kaiser's formulation](https://arxiv.org/pdf/0911.2809#page=1) supplies $d$ edge-disjoint spanning trees. The imposed determinant condition forces equality across at least one edge, a contradiction. This proves Theorem 1. The rank method is a standard application of [Whiteley's union of graphic matroids](https://doi.org/10.1137/0401025). Its role here is to handle unknown assignments of the observed maxima.

### Large damage budgets and stability

Call a list full spark if any $d$ positions are linearly independent. When $t\ge d(d-1)$ it suffices for the entire list of $dn$ rows to be full spark. Indeed if the two unmatched sets have sizes $u,v$ with $u+v\le d$, each of their $uv$ pairs can account for at most $d-1$ matches. But
$$
                 (u+v)n-t > uv(d-1)
$$
since $(u+v-1)t\ge uv(d-1)$. This weaker design condition matters for bounding the integer lengths uniformly in $t$.

Both constructions give a quantitative stability statement. Normalize rows to sum one. Let $C$ bound the maximum absolute row sum of the inverse of every pinned tree matrix used by the generic construction, including the two-vertex cases. In the large-$t$ construction use just the two-vertex matrices. Suppose the two families' normalized answers differ by at most $\epsilon$ except at $t$ positions, and
$$
                            (C+1)\epsilon<g/3 .
$$
Then their profiles admit a bijection of maximum coordinate error at most $C\epsilon$. To prove this, remove matched pairs of profiles one at a time. A remaining private profile cannot be answered by an already removed profile opposite it. That profile is within $C\epsilon$ of a removed profile on the same side, which loses by more than $g/3$. If an anchor is shared, inversion gives a new matched pair. Otherwise use the same graph. In the generic case pin at a chosen vertex of the packed trees. Inversion gives every other vertex in the packing within $C\epsilon$ of the pinned one, including an opposite neighbor. In the full-spark case some edge pair is repeated at least $d$ times and can be inverted. Continue until all profiles have partners. The condition is on clean-table differences and the constant depends on the chosen panel.

## 5. Trading the count against integer length

For $L\ge c+1$ define
$$
 \Phi_d(L,R)=
 \begin{cases}
      1+L(L-R)/R,& d=2,\\
      \min\{L^{d/(d-1)}/R,\ (L/R)^{(d-1)/(d-2)}\},&d\ge3 .
 \end{cases}
$$
The full tradeoff, up to constants in the excess over $dt$, is
$$
                \boxed{N(L)-dt\ \asymp_d\ 1+t/\Phi_d(L,R).}       \tag{5}
$$
The estimates also give (2) for the threshold of **exact** optimality. The geometric ingredients are related to [Bárány, Harcos, Pach and Tardos, Theorems 1 and 2](https://arxiv.org/pdf/math/0102030#page=2), who compare covering by subspaces and selecting vectors in general position for symmetric bodies. We give the details needed here, including the positive, strongly unbalanced coordinates and simultaneous independence across multiple collections.

### A hyperplane cover

Every collection fits inside a box with one side $L$ and the other sides $U=L/R\ge1$. Its integer vectors are covered by $O_d(\Phi_d)$ homogeneous hyperplanes.

For $d=2$ and $L<2(R+1)$ there are just $L-c+1$ rays. Their lines suffice. For $d\ge3$, first ignore the distinguished coordinate. Among all integer coefficient vectors in $\{0,\ldots,\lceil C_d U^{1/(d-2)}\rceil\}^{d-1}$, two have the same dot product with the off-coordinate entries of any given word. Indeed for large fixed $C_d$ the number of vectors exceeds one plus $(d-1)U\lceil C_d U^{1/(d-2)}\rceil$. All nonzero differences give at most $O_d(U^{(d-1)/(d-2)})$ hyperplanes.

For the other term put $M=(LU^{d-1})^{1/(d-1)}$. It is the smaller term precisely when $M\ge L$ for $d\ge3$, and $M\ge L$ always for $d=2$. Use coefficient boxes with entries from zero through $\lceil C_d M/L\rceil$ on the distinguished coordinate and $\lceil C_d M/U\rceil$ elsewhere. There are at least $C_d^d M$ vectors and at most $d(C_d+1)M+1$ possible dot products. The same argument gives $O_d(M)$ hyperplanes. For $d=2$ and $L\ge2(R+1)$, $M=L^2/R$ is within a factor two of $\Phi_2$.

If a collection uses $n_i$ rows, some covering hyperplane contains at least $n_i/O_d(\Phi_d)$ of them. At least $t+1$ must lie outside it. This proves the lower half of (5) together with $n_i\ge d+t$. At the exact count $n_i=d+t$, each covering hyperplane can contain at most $d-1$ rows. Hence $\Phi_d\gtrsim_d d+t$. Inverting, and using $L\ge R$ for $d=2$, proves the lower half of (2).

### A simultaneous construction with integer rows

Write
$$
 P_d(n,R)=\max\{(nR)^{(d-1)/d},\ R n^{(d-2)/(d-1)}\}.
$$
We construct $n$ strongly anchored rows per coordinate, globally full spark, all of length $O_d(P_d(n,R))$. For the construction only, write $W=2R$.

Choose a prime $q$ between $C_d n$ and $2C_d n$ by [Bertrand's postulate](https://mathworld.wolfram.com/BertrandsPostulate.html), where $C_d$ is sufficiently large. For a given anchor $i$, call a one-dimensional subspace of $\mathbb F_q^d$ good if it has a nonzero representative lifted to an integer vector $w\ge0$ with
$$
        w_i>W\sum_{j\ne i}w_j,\qquad \|w\|_1=O_d(P_d(q,W)).
$$
A fraction at least $2^{-d-1}$ is good, as we now show.

Take $\xi=1/(12d)$ and $\beta=(\xi/4)^d$. First suppose $W\ge\beta q^{1/(d-1)}$. For any projective point, place its $q$ multiples, represented in $[0,q)^d$, into boxes of off-coordinate side $U_0=4q^{(d-2)/(d-1)}$, ignoring coordinate $i$. There are fewer than $q$ boxes for sufficiently large $q$, since $\lceil q/U_0\rceil^{d-1}<q$. A difference gives a nonzero representative with off-coordinates of absolute value at most $U_0$. After signs are made nonnegative, choose coordinate $i$ in its residue class strictly above $W$ times the off-coordinate sum and at most $q$ above that threshold. This has the required length since $q\le\beta^{-1}W q^{(d-2)/(d-1)}$. Changing signs can change the projective point. The group of at most $2^d$ coordinate sign changes covers all points by translates of the good set, giving the claimed fraction.

Now suppose $W<\beta q^{1/(d-1)}$. Put
$$
     U_0=\xi(q^{d-1}/W)^{1/d}>4q^{(d-2)/(d-1)},\qquad
     A_0=C W U_0,\qquad C=2^{d+1}/\xi^d .
$$
Use boxes of side $A_0$ at $i$ and $U_0$ elsewhere. If $A_0\ge q$ the previous off-coordinate count suffices. Otherwise the box count is at most $2^d q^d/(A_0U_0^{d-1})=q/2$. A difference thus gives a nonzero representative of absolute entries at most these side lengths. The number of projective points that can have such a representative with $|w_i|\le (d-1) W U_0$ is at most
$$
 (2(d-1)W U_0+1)(2U_0+1)^{d-1}
       \le d\,3^d \xi^d q^{d-1}<q^{d-1}/2 .
$$
There are at least $q^{d-1}$ projective points. At least half therefore have the required strict dominance in absolute values. Sign changes as before finish the fraction bound. The length is $O_d(W U_0)=O_d(P_d(q,W))$.

Finally take the $q$ projective points represented by $(1,z,\ldots,z^{d-1})$ for $z\in\mathbb F_q$ and apply a uniformly random invertible linear transformation over $\mathbb F_q$. Each image is uniform. Each pair of distinct images is uniform among ordered distinct points, since the two representatives are independent. For each anchor the number of good images has mean at least $2^{-d-1}q$ and variance at most $q$, by nonpositive pairwise covariances. Chebyshev's inequality and a union bound show that some transformation gives at least $dn$ good images for each of the $d$ anchors. Select $n$ images per anchor without reuse and lift them. Every $d$ chosen representatives are independent modulo $q$ by the Vandermonde determinant. Hence they are independent over the reals. This is an existence proof with a finite search procedure.

### Consequences

For $t\ge d(d-1)$ take $n=d+t$ and apply the full-spark argument in Section 4. For smaller $t$ apply the bounded-$t$ generic construction in that section. This proves the upper half of (2) for all $t$.

For $L\ge C'_d R$ with a sufficiently large constant, choose $h\asymp_d\Phi_d(L,R)$ so that any count $d(d+t')$ with $0\le t'<h$ is attainable at cap $L$. This follows by substituting a sufficiently small constant times $\Phi_d$ for $h$ in (2). Split $a=t+1$ into $\lceil a/h\rceil$ positive pieces of size at most $h$. For a piece $u$ use a panel of distance at least $u$ with $d(d+u-1)$ rows. Concatenating panels adds Hamming distances, so the total cost is
$$
                     d\left(a+(d-1)\lceil a/h\rceil\right).
$$
For $L<C'_d R$ and $d\ge3$, $\Phi_d$ is bounded by a constant depending on $d$. Use the repeated shortest panel. In dimension two (2) contains the additional floor $R$ in the length. For $L<C'_2 R$, the exact ray formula in Section 3 gives (5) whenever $L\ge 2R+2$, using the rays $(u,1)$ for $\lceil R\rceil\le u\le L-1$. For $L<2R+2$, the $L-c+1$ rays give $h\asymp\Phi_2$ directly, and again the formula of Section 3 applies.

## 6. Private frequencies and the cost of a third profile

The following proof of (3) also specifies the parameter dependence behind the order estimate.

**Upper bound.** It suffices to consider a winning frequency supported on at most $s=\min(d,m-1)$ coordinates. For one profile use any axis. For a specified $x$ with $h-1\ge1$ rivals, maximize $\gamma$ over the probability simplex under the inequalities $q\cdot(x-y)\ge\gamma$ for all other $y$. At an optimal vertex, $j$ positive coordinates of $q$ leave $j$ degrees of freedom counting $\gamma$ and the normalization. Thus at least $j$ rival constraints must be tight, giving $j\le h-1$. Enlarge the support to some $s$-set if needed.

Let $n=\lceil 2sR\rceil$. On every $s$-element coordinate face use all nonnegative integer rows $w$ of cost $n$ supported there. There are at most
$$
             \binom ds \binom{n+s-1}{s-1}
$$
such choices. Round the positive entries of $nq$ up or down preserving their sum. This costs at most $s$ in $\ell_1$, so $x$ beats all rivals by at least $ng-sB\ge B$ at one of the $w$. Consequently it wins on every $w+e_j$ as well.

Query $w$ and all $w+e_j$. The row with entries $H_A(w+e_j)-H_A(w)$ dominates any winner at $w$, and equals $x$ when $w$ is its promised test. Taking the distinct minimal rows therefore recovers the entire family. The maximum length is $n+1$.

For damage, if $s=d$ repeat this panel $t+1$ times. Since constants may depend on $s$, this suffices for the claimed order. If $s<d$, then $m=s+1$. For each $w$ choose $m(d-1)+t+1$ distinct directions $w+v$, where the $v$ are rational probability vectors in general affine position, and clear denominators. Any $d$ such directions are linearly independent. Such vectors exist by a small rational affine copy of the moment curve in the probability simplex. At an anchor for $x$ all these readings are supplied by $x$. Even after $t$ deletions some single competing profile must match at least $d$ of them. Independence forces equality. Apply this to both families. This damaged-case count does not impose the clean length cap.

**Lower bound.** For $s=1$ use Section 2. For $s\ge2$ let $\delta=4/R$ and choose each $s$-subset $T$ of the coordinates in turn. Identify its probability simplex with $\Delta_T$. Consider all $p\in\Delta_T$ satisfying
$$
           2s\delta\le p_i\le 3/4 \quad(i\in T).
$$
This domain occupies at least $4^{1-s}$ of the relative simplex volume. Indeed it contains a copy of the simplex scaled by $1/4$ about the uniform point, since $R\ge32s^2$.

Use $s$ fixed rivals indexed by $i\in T$ and a moving profile $x$ near $x^0$. Take $\lambda=B/2$ and define
$$
 \begin{aligned}
  x^0 &= \lambda\mathbf1_T+\tfrac32g\,\mathbf1,\\
  y^i &=\lambda\big(\mathbf1_T+e_i-p_i\mathbf1_T+\mathbf1_{T^c}\big),\\
  \|x-x^0\|_\infty&<g/4 .
 \end{aligned}
$$
All entries lie in the prescribed box. Every $y^i$ wins at $e_i$ by at least $g$ against all others, using $1-p_i\ge1/4$. At $p$, $x$ wins by at least $5g/4$. This family has size $s+1\le m$.

For a normalized measured direction $q$ let $w=\sum_{j\notin T}q_j$. The only readings that could depend on $x$ obey
$$
                q_i-(1-w)p_i+w\le\delta\quad(i\in T).             \tag{6}
$$
Indeed otherwise some $y^i$ beats $x$ on the entire moving box. For each $T,p$ the measured directions satisfying (6) must span after any $t$ deletions by the same invisible-perturbation argument as before. Hence there must be at least $d+t$ of them.

Summing (6) gives $w\le\delta$. Applying it to all but one coordinate gives
$$
 q_i\ge(1-w)p_i-(s-1)(\delta-w)\ge p_i-(s-1)\delta>\delta .
$$
Thus $T$ is uniquely identified by $q$ as the coordinates exceeding $\delta$. Moreover (6) implies $p_i\ge q_i-\delta$. The volume of such $p$ inside the whole simplex is bounded by the relative factor $(w+s\delta)^{s-1}\le((s+1)\delta)^{s-1}$, by subtracting these lower bounds. Averaging the requirement of at least $d+t$ rows over the permitted $p$ and summing over $T$ yields
$$
       N\ \ge\ (d+t)\binom ds
                       \left(\frac{R}{16(s+1)}\right)^{s-1}.
$$
This proves Theorem 4. The power of $R$ is sharp at fixed $s$. The constants in this estimate do not settle growing-$s$ asymptotics.

## 7. Finding a real profile using words of bounded length

This section gives the local search used in Theorem 5. The main geometric observation controls a split **even when a positive measured discrepancy is arbitrarily small**.

**Splitting lemma.** Work in an open $\ell_1$ ball of center $c_0$ and radius $\rho$ contained in the positive orthant. Put $\sigma=\rho/3$ and query the center and the $2d$ points $c_0\pm\sigma e_i$. Let
$$
 \alpha_i=\frac{H(c_0+\sigma e_i)-H(c_0-\sigma e_i)}{2\sigma},
 \qquad
 u_i=\frac{H(c_0+\sigma e_i)+H(c_0-\sigma e_i)}2-H(c_0),
 \qquad u=\max_i u_i.
$$
Here $H=H_A$. If $u=0$, every center winner is exactly $\alpha$. If $u>0$, choose $i$ attaining it. The two open balls of radius $\sigma$ around $c_0\pm2\sigma e_i$ lie in the parent ball. Their sets of possible winners, taken over all directions in the respective balls, are disjoint.

**Proof.** For each true profile $x$, put $r_x=H(c_0)-c_0\cdot x\ge0$ and $b_x=\sigma(x-\alpha)$. The observations imply
$$
 |(b_x)_j|\le r_x+u_j,\qquad
 F(z):=H(c_0+\sigma z)-H(c_0)-\sigma z\cdot\alpha
      =\max_x (z\cdot b_x-r_x).
$$
The zero case follows for every $r_x=0$. Otherwise, at $z=e_i$ a winner has $(b_x)_i=r_x+u$, and at $z=-e_i$ a winner has $-(b_x)_i=r_x+u$. Hence for $\|v\|_1<1$,
$$
                  F(\pm2e_i+v)>u.
$$
Indeed the corresponding witness gives at least $2(r_x+u)-r_x-\|v\|_1(r_x+u)>u$. If one $x$ won at a point in each child, adding its two compensated values would give strictly less than $2(r_x+u)-2r_x=2u$, a contradiction. ∎

**Cost of stopping early.** Let $0<\alpha_0<1/2$ be fixed. Use the lemma breadth first. Stop after a full level as soon as the number of successful leaves is at least $\alpha_0$ times the total number of evaluated nodes. Keep their recovered profiles and discard any pending branches. The leaves certify distinct profiles by disjointness. Every split carries two nonempty disjoint winner sets, so at most $2k-1$ nodes can ever be evaluated in an extraction. If the rule has not stopped at cumulative count $V$, the next cumulative count exceeds
$$
                       2(1-\alpha_0)V .
$$
Indeed every evaluated nonleaf generates two children, all of which will have been evaluated by then. Consequently the last depth $D$, with depth zero at the initial center, satisfies
$$
        3^D\le (2k)^\nu,\qquad
        \nu=\frac{\log 3}{\log(2(1-\alpha_0))}.
$$
The node count is at most $1/\alpha_0$ times the number of recovered profiles. No upper bound on $k$ is required.

## 8. Adaptive recovery, including irrational switches

An obstacle is that a facet normal obtained from known real profiles may have irrational ratios. Rounding it to a word can give a tiny positive discrepancy, too small to use for a bounded-length search. The following ordered shifts ensure that each check either starts a robust search or certifies an exact facet of an auxiliary hull that will survive all subsequent discoveries.

Fix $\eta>0$. Choose $\alpha_0>0$ so small that $\nu\le\log_2 3+\eta/2$. Put $\lambda=\eta/2$, and assign the $j$th discovered profile the shift
$$
                        \tau_j=(g/2)j^{-\lambda}.
$$
An arbitrary fixed order can be used within a simultaneous discovery. At $l\ge1$ recovered profiles $x_1,\ldots,x_l$, write
$$
 S=\{x_1,\ldots,x_l\},\qquad
 P_l=\operatorname{conv}\{x_j+\tau_j\mathbf1:1\le j\le l\}
                        -\mathbb R_{\ge0}^d,\qquad
 G_l(p)=\max_{j\le l}p\cdot(x_j+\tau_j\mathbf1).
$$
All shifted profiles remain vertices, since their private frequencies lose less than $g$ in relative lead. Use $\Delta=\tau_l-\tau_{l+1}>0$. It is at least $c_\eta g\,l^{-1-\lambda}$ for a constant $c_\eta>0$, by integration. Let $p$ be the outward normal of a facet, normalized to be a probability vector. Choose
$$
 M=\left\lceil 32dB/\Delta\right\rceil,\qquad q=w/M,
 \qquad \|q-p\|_1\le d/M,\quad w\ge0,\quad\|w\|_1=M
$$
by integer rounding. Ask for $H(w)$ and rescale to obtain $H(q)$.

* If $H(q)\le G_l(p)-\tau_{l+1}-\Delta/2$, certify the facet. Indeed $|H(p)-H(q)|\le B d/M\le\Delta/32$. Every later profile shifted by at most $\tau_{l+1}$ will satisfy the old facet inequality strictly. The old facet therefore persists, with its original supporting hyperplane.
* Otherwise $G_l(p)\ge H_S(p)+\tau_l$ gives $H(q)-H_S(q)>\Delta/2-\Delta/32$. Use the search of Section 7 in the open ball centered at $c_0=q+\mathbf1/M$ of radius $1/M$. It is in the positive orthant. Every direction $z$ in this ball has $\|z-q\|_1<(d+1)/M$, hence $H(z)-H_S(z)>0$ by the $2B$ Lipschitz bound. Only new profiles can be returned.

Rebuild after a discovery, retaining the certifications. If all facets are certified, every undiscovered $x$ would satisfy $x+\tau_{l+1}\mathbf1\in P_l$. At a private frequency for $x$, its unshifted lead is at least $g$, while all shifts are at most $g/2$. This is impossible.

For the initial discovery use any rational probability vector $q=w/M$, for instance $e_1$, with $M=\lceil32dB/g\rceil$ and the same ball. No facet test is necessary. At depth $D$ of any extraction, all queries have integer representatives on clearing the common denominator $M3^{D+1}$. Their lengths are at most $2M3^{D+1}$ because every queried point is within $(d+1)/M$ of a probability vector. This proves the stated cap $O_\eta(d R k^{1+\log_2 3+\eta})$.

The total number of evaluations inside the searches is at most $(2d+1)k/\alpha_0$. At most $k-1$ failed checks cause new searches. Each certified facet survives in the final shifted hull. To bound its facets, homogenize using the $k$ rays $(x_j+\tau_j\mathbf1,1)$ and the $d$ horizontal rays $(-e_i,0)$. A hyperplane section strictly positive on these rays gives a $d$-polytope with $k+d$ vertices and one additional simplex facet at height zero. [McMullen's upper bound theorem](https://doi.org/10.1112/S0025579300002850) bounds its facet count by $F_d(k+d)$. This proves the upper bound of Theorem 5. The facet term concerns the **shifted** hull. There is no assumption that it has the same face incidences as the original.

### Why the count has the right order

Fix $d,k$. There is an interior $k$-profile family whose downward hull has $F_d(k+d)-1$ facets. To see this, homogenize a cyclic polytope on $k+d$ vertices. Use a supporting form of a chosen simplex facet as the new height. An invertible map sends the $d$ independent homogeneous generators there to $(-e_i,0)$. All other generators can be normalized to height one. Taking the height-one section gives the desired downward hull, and a common positive scaling and translation puts its vertices inside the open box. This is the compactification argument from the earlier Graviterra facet-count note.

Each profile wins strictly somewhere. For each facet choose an open-box point in its relative interior, possible by moving slightly from an incident vertex toward the relative interior. Among normalized directions its support equality holds exactly at that facet's normal. Choose disjoint neighborhoods of the finitely many normals. A sufficiently small positive displacement of each selected point along $\mathbf1$ produces a new profile winning strictly at that normal, losing off its neighborhood and preserving all the old profiles' strict exposures. For the last assertion choose the old witnessing directions distinct from all facet normals before making the displacements. Compactness and finiteness justify a common positive choice of displacement, and then a positive common lower bound on all the resulting leads. For sufficiently small $g/B$, all these one-profile augmentations are allowed. Thus a strategy correct at unknown size needs a query in every neighborhood on the original input. This gives $F_d(k+d)-1$ queries.

Separately, choose $k$ interior profiles with leads strictly bigger than $g$ and no tie on any integer direction. This is possible by small perturbation avoiding countably many proper hyperplanes. A transcript with fewer than $dk$ queries leaves one winner without $d$ independent winning rows. A small perturbation perpendicular to its winning rows preserves the entire strict transcript and all promises. This proves a worst-case lower bound of $\max\{dk,F_d(k+d)-1\}$, up to taking $R$ sufficiently large depending on $d,k$. The upper bound and the lower bound treat deterministic adaptive procedures.

## 9. Comparison and scope

The private-coordinate model extends the earlier Graviterra pair-panel result to any unknown number of profiles and separates the optimal count from the optimal length under damage. The private-frequency model removes the coordinate promise. As an example, at fixed $d\ge2$, allowing up to three profiles gives fixed-panel cost of order $B/g$ as $g/B\to0$ but bounded adaptive query count, in both cases with clean word length of order $B/g$ up to constants.

[Dobkin, Edelsbrunner and Yap, Theorem 7](https://pub.ista.ac.at/~edels/Papers/1990-01-ProbingConvexPolytopes.pdf#page=6) already give a vertex-plus-facet bound for unrestricted hyperplane probing of bounded convex polytopes. [Audet and Hare, Sections 4.2–4.3](https://arxiv.org/pdf/1609.02928#page=13) give low-vertex reconstruction using directional derivatives. The earlier Graviterra discovery procedure uses rational facet rays of intermediate hulls and has no uniform cap on integer word lengths. The new adaptive argument uses a quantitative exposure promise, permits real coordinates, and controls both the count and the integer word lengths. These comparisons establish nearby antecedents, without claiming publication priority.

The companion [margin and frequency analysis](frequency-cost.md) makes the dimension dependence of the length bound uniform. [Three copies](three-copies.md) identifies a sharp threshold for large leads.

The exact count for arbitrary integer caps beyond Section 3 in dimensions at least three, uniform growing-$s$ constants in (3), and the optimal dependence on $k$ in the adaptive length cap remain open in this analysis.

