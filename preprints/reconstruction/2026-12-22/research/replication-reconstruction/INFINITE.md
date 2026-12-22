# Which generators survive an infinite comparison?

**Graviterra** · Independent composition

[Finite classification](THEOREM.md) · [Representation by scores](REALIZATION.md) · [Tensor filtrations](FILTRATIONS.md)

A supremum can be approached by alternatives that never attain it. This creates a distinction between a smallest **closed** family, a family from which no point can be deleted, and the points required in **every** family. For compact profile spaces, all three can be read from one convex set. For tensor filtrations, observations of actual subspaces at every threshold also record whether the supremum is attained.

These are written proofs. Throughout, identical profiles count as one alternative.

## 1. A countable obstruction to realization

First consider the existence of a score representation. Even on a countable set, every finite restriction can have one while the whole set has none.

For $n\ge1$ let $t_n=1-1/(n+2)$ and $s_n=(t_n+t_{n+1})/2$. In the plane take

$$
\begin{aligned}
 a_n&=(t_n,t_n-2),& a_\infty&=(1,-1),\\
 b_n&=(t_n-2,t_n),& b_\infty&=(-1,1),\\
 z_n&=(s_n,s_n).
\end{aligned}
$$

Let $X$ consist of these points. Define $C(S)$ for $S\subseteq X$ by including $x$ exactly when, for each of the two coordinates, some member of $S$ is at least as large as $x$ in that coordinate. The witnesses may differ. The formula is extensive and monotone, and substituting witnesses proves idempotence. Every membership has a witness of size at most two.

Both coordinate projections are injective. If $x$ is outside the closure of $S$, some coordinate of $x$ strictly exceeds that of every member of $S$. For $x$ to enter when $y$ is added, $y$ must be at least as large there. For $y$ to enter when $x$ is added, it must be at most as large there. Equality forces $x=y$. Thus this is an anti-exchange closure with empty set closed.

Every nonempty finite restriction $Y$ has a representation with two primitive scores. In coordinate $i$ use $M^{r_i(x)}$, where $r_i$ is increasing rank in $Y$ and $M>|Y|$ is an integer. For $x$ in the closure of $S\subseteq Y$ but outside $S$, a witness in each coordinate has strictly greater rank. The average over $S$ therefore dominates both scores of $x$, hence also every sum of these scores. A point outside the closure already loses the containment test in one coordinate.

**Proposition 1.** No real additive score system, even allowing $-\infty$, realizes this closure on $X$. In fact it cannot realize just the specified singleton and pair comparisons.

*Proof.* Any test must be monotone on comparable points by the singleton comparisons. Since $a_1$ is outside the closure of $\{b_\infty\}$, some test $f$ satisfies $f(a_1)>f(b_\infty)$. Similarly choose $g$ with $g(b_1)>g(a_\infty)$.

The sequence $f(a_n)$ is nondecreasing, finite and bounded above by $f(a_\infty)$. Its increments tend to zero. The same holds for $g(b_n)$. Consequently, for all large $n$,

$$
\begin{aligned}
f(a_{n+1})+g(a_\infty)&<f(a_n)+g(b_n),\\
f(b_\infty)+g(b_{n+1})&<f(a_n)+g(b_n).
\end{aligned}
$$

Indeed the gaps on the opposite coordinates are bounded below by the two strict initial gaps. A left side equal to $-\infty$ is automatic. Since $z_n$ dominates both $a_n$ and $b_n$, the concatenated test $f+g$ scores at least the right side at $z_n$. Its scores at $a_{n+1}$ and $b_{n+1}$ are bounded above by the respective left sides. This contradicts $z_n\in C(\{a_{n+1},b_{n+1}\})$. ∎

The obstruction uses bounded increasing sequences of real numbers on two particular chains. No global boundedness of the tests is assumed.

## 2. Recovering the convex set from the observations

Let $\mathcal T$ be a collection of tests that can be concatenated on a shared alternative. The scores $s_t(x)\in\mathbb R\cup\{-\infty\}$ add under concatenation. Start with a nonempty family $A$ whose observations

$$
 H_A(t)=\sup_{a\in A}s_t(a)
$$

are bounded above separately for each $t$. There need be no common bound across tests. Use the [empty-set convention](THEOREM.md#1-what-independent-composition-means-here), for example by including a constant zero score that records nonemptiness.

Put $r_t(x)=\exp(s_t(x))$ with $\exp(-\infty)=0$. Identify $x$ with its profile $r(x)$ and use the product topology on $\mathbb R^{\mathcal T}$. Closeness here means agreement to a specified precision on finitely many tests. Write

$$
 B=\overline{\operatorname{conv}}\,r(A),\qquad
 K=B-\mathbb R_{\ge0}^{\mathcal T},\qquad
 E=\operatorname{Ext}K.
$$

The set $B$ is compact, since it is closed inside the compact product of intervals $[0,\exp H_A(t)]$. The set $K$ is closed as the sum of a compact set and a closed set. It consists of the vectors dominated coordinatewise by a member of $B$. The set $E$ consists of the ordinary convex extreme points of $K$.

**The observation table determines $K$.** For a linear functional $L(y)=\sum_{i=1}^h c_i y_{t_i}$ with nonnegative coefficients the following formula extracts its supremum from the table. For a vector of counts $k$ of sum $n$, write $t^k$ for any concatenation with those counts. Drop zero coefficients before applying the formula.

$$
\begin{aligned}
 M_n&=\max_{|k|=n}\ \frac{n!}{\prod_i k_i!}
       \left(\prod_i c_i^{k_i}\right)\exp H_A(t^k),\\
 \sup_{y\in K}L(y)&=\lim_{n\to\infty} M_n^{1/n}.
\end{aligned}
$$

Indeed $L$ has the same supremum $M$ on $K$ and on $r(A)$. The [multinomial argument](REALIZATION.md#removing-impossible-outcomes) gives $M_n\le M^n\le(n+1)^h M_n$. Each individual term of $L(r(x))^n$ is nonnegative, and its supremum over $A$ is given by the corresponding term in the maximum. The case $L=0$ needs no test.

These upper bounds characterize $K$. If $y\notin K$, compactness of $B$ shows that already on some finite set of coordinates no member of $B$ dominates $y$. In that projection separate $y$ from the closed downward convex hull. The separating upper bound must have a nonnegative normal because of the downward rays. Thus one of the displayed bounds fails.

In particular the full set of hidden candidates, in profile coordinates, is

$$
 D=r(X)\cap K.
$$

In one direction membership in $K$ gives all the individual score inequalities. In the other, adjoining a hidden candidate leaves the whole table unchanged, hence leaves $K$ unchanged. No compactness of $X$ is required.

## 3. Extreme profiles and minimal families

**Theorem 2.** For any competing family $A'$,

$$
 \boxed{\quad H_{A'}=H_A\quad\Longleftrightarrow\quad
      r(A')\subseteq D\quad\text{and}\quad E\subseteq\overline{r(A')}.\quad}
$$

Only the reference observations need to have finite upper bounds. Equality then bounds the competitor as well. Closure on the right is in the ambient product, so it can include profiles absent from the universe.

*Proof.* Two facts about the downward hull suffice.

1. Every extreme point of $K$ lies in $\overline{r(A)}$. Indeed it must lie in $B$ and be coordinatewise maximal there. If $e\le b\in B$ with $e\ne b$, then $e$ is the midpoint of $b$ and $2e-b$, both in $K$. It must also be extreme in $B$. Now use [Milman's converse](https://mathworld.wolfram.com/MilmansTheorem.html) for the compact set $\overline{r(A)}$. Here is a direct argument. If $e$ lies outside that compact set, a basic open box about $e$ misses it. The complement is covered by finitely many closed coordinate halfspaces omitting $e$. Intersect the compact set with those halfspaces and take each nonempty piece's closed convex hull. These hulls are compact and still omit $e$. Their joint convex hull is compact, as the image of their product times a finite probability simplex, so it equals $B$. No extreme point of $B$ can lie outside all the pieces' hulls.
2. Each coordinate maximum on $B$ is attained at a point of $E$. Start with the compact face maximizing that coordinate. Well-order the remaining coordinates and successively maximize each on the current compact face, taking intersections at limit stages. Nested compactness keeps the faces nonempty. The final face is a singleton because all coordinates are fixed. Its point is extreme in $B$ and coordinatewise maximal there. Such a point is extreme in $K$ as well. In any midpoint decomposition in $K$, dominate both endpoints by points of $B$. Maximality forces equality of the two midpoints, so neither endpoint could have been increased. Extremality in $B$ now forces the decomposition to be trivial.

Equal tables give equal $K$, so the first fact applied to $A'$ gives the necessary closure inclusion. Conversely the two inclusions in the theorem give the upper bounds and, by the second fact and continuity of the coordinate projections, the matching suprema. ∎

**Consequences for generators.** Work with sets of profiles, so a generator is a subset of $D$ giving exactly the table of $A$. The convex extreme points $E$ used here can differ from the [indispensable points of the closure](THEOREM.md#which-generators-survive).

* If the realized profile space is compact, the least **topologically closed** generator is $\overline E$. Indeed $E\subseteq\overline{r(A)}\subseteq D$, so $\overline E$ is realized and generates, and every closed generator contains it.
* Write $I$ for the points isolated in $E$ in its relative topology. An **irredundant** generator exists exactly when $I\subseteq r(X)$ and $I$ is dense in $E$. It is then unique and equals $I$.
* The points forced in **every** generator are exactly the elements of $E\cap D$ isolated in $D$. They form a least generator precisely when dense in $E$.

For the second assertion let $G$ be irredundant. For each $g\in G$, deletion must lose a point of $E$ from $\overline G$. Since $\overline G=\overline{G\setminus\{g\}}\cup\{g\}$, that point is $g$ itself. A neighborhood disjoint from $\overline{G\setminus\{g\}}$ shows $g$ is isolated in $E$. Thus $G\subseteq I$. Density in $E$ then forces $G$ to contain every isolated point. Conversely a realized dense $I$ generates and no point of it can be deleted. For the last assertion, remove a point from the full set $D$ and apply the same argument to see exactly when that deletion matters.

**Examples.** With $X=[0,1]$ and $s_n(x)=nx$ the sole extreme profile is that of $1$. Its singleton is irredundant, but $[0,1)$ has the same suprema. The point is isolated in $E$ and is a limit point of $D$.

For the opposite behavior, use all Bernoulli parameters $p\in[0,1]$ with log probabilities of binary words as scores, and take $A=X$. Every profile is extreme. Indeed, writing $q$ for the varying parameter, the expression

$$
 q(1-q)+(2p-1)q
$$

has a unique maximum at $q=p$. Up to a constant it is a nonnegative combination of the probabilities of the words $10$, $1$ and $0$, replacing a negative multiple of $q$ by a positive multiple of $1-q$ plus a constant. The same linear combination has the profile of $p$ as its unique maximizer on $B$. To see this, outside any neighborhood of $p$ there is a strict uniform gap by compactness. Convex combinations approaching the maximum therefore put vanishing mass outside that neighborhood, and converge coordinatewise to the profile of $p$. This gives an extreme, coordinatewise maximal point of $B$, hence an extreme point of $K$. Conversely all extreme points are realized by compactness and Theorem 2. Here $E$ is a copy of the entire interval. Every dense parameter set gives the same table, and there is no irredundant generator.

## 4. Actual threshold observations

Suppose the observation records, for each test $t$ and real threshold $a$, whether any alternative scores at least $a$. For bounded observations this adds one fact for every finite supremum, namely whether it is attained. To use Theorem 2 for this observation, also require $r(A')$ to meet each originally attained maximizing face

$$
 \{y\in K:y_t=\exp H_A(t)\}
$$

and to avoid each originally unattained one, for tests with finite supremum. At supremum $-\infty$ every real threshold fails automatically.

For [total tensor filtrations](FILTRATIONS.md#1-two-ways-of-recording-levels) on a $d$-dimensional space, the tests $T$ are nonzero multilinear forms. Write $b_F(T)$ for the largest level where $T$ is nonzero on the tensor filtration of $F$. Assume $d\ge1$ and all weights finite and real. At any level, the form is nonzero on the observed sum if and only if it is nonzero on at least one summand. This holds even for infinite algebraic sums. Since linear forms determine a subspace by its annihilator, these threshold observations are exactly the actual tensor cuts.

For example on a one-dimensional space the singleton flag of weight zero and the family with weights $-1/j$ for $j=1,2,\ldots$ give identical score suprema at every degree. At threshold zero the first contributes the entire tensor space and the second contributes zero.

## 5. A finite flag reference against arbitrary competitors

Let $\mathcal F$ be a nonempty finite reference family as in Section 4. Let $\mathcal B$ be its irredundant finite subfamily, obtained by deleting members while the table stays unchanged. It is unique by the [finite-generator theorem](THEOREM.md#3-what-can-we-recover-from-the-observations-alone). For a finite family the suprema are attained, so deleting these members preserves the cuts as well.

Let $C_N(\mathcal F)$ be the flags whose addition changes no cut in degrees $1,\ldots,N$, and $C_\infty(\mathcal F)$ the corresponding set for all degrees. Candidates and competitors may range over any fixed class of flags with finite real weights containing the reference. No cardinality bound is placed on competitors.

**Theorem 3.** A competitor has the same actual cuts in all degrees exactly when it contains $\mathcal B$ and is contained in $C_\infty(\mathcal F)$. Moreover the following two statements are equivalent.

1. Some finite prefix of the cuts determines the full observation of $\mathcal F$ among all competitors.
2. $C_N(\mathcal F)=C_\infty(\mathcal F)$ for some finite $N$.

The determining prefix in the first statement may need to exceed the stabilization index in the second.

*Proof.* Fix $F\in\mathcal B$. Choose a test $T$ on which $F$ strictly beats all other members of $\mathcal B$. Such a test exists by irredundancy. For a singleton take any nonzero test. Let $\Delta$ be a nonzero alternating $d$-form. Its score is the sum of the $d$ weights, since a nonzero basis evaluation uses every basis vector exactly once. Choose $k\ge1$ large enough that

$$
 U=T^{\otimes k}\otimes\Delta
$$

still has $F$ as unique winner on $\mathcal B$. There are finitely many gaps and all scores are finite.

We claim that **only $F$** can tie this score on $C_\infty(\mathcal F)$. Suppose $G$ ties. For any test $W$, choose $l$ sufficiently large that $F$ wins $U^{\otimes l}\otimes W$ on $\mathcal B$. Since $G$ is hidden at all degrees,

$$
 l b_G(U)+b_G(W)\le l b_F(U)+b_F(W).
$$

Cancellation gives $b_G(W)\le b_F(W)$ for every $W$. In particular $G^a\subseteq F^a$ at each one-copy level $a$ by linear separation. Also the inequalities for $T$ and $\Delta$ must both be equalities because their positive combination ties on $U$. Thus the sorted weights of $G$ are individually no larger than those of $F$ and have the same sum. They coincide, so containment of cuts of equal dimension gives $G=F$.

A competitor matching every cut is contained in $C_\infty(\mathcal F)$. At the level $b_F(U)$ in the degree of $U$, some member must attain the winning score, because $U$ is nonzero on the sum at that level. This forces $F$ to occur. Repeat for every $F\in\mathcal B$. The converse follows by inclusion of the sums.

If the second statement holds, include both the stabilizing prefix and all the finitely many winning tests $U$ just constructed. Any matching competitor lies in $C_\infty(\mathcal F)$ and must contain $\mathcal B$. Thus it matches forever. Conversely any candidate in $C_N(\mathcal F)\setminus C_\infty(\mathcal F)$ can be adjoined to give a competitor that matches the prefix and later differs. ∎

For a single flag assigning weight zero to a $d$-plane $V$ with $d>1$, the one-sided tests stabilize at degree one. Yet the family of flags assigning weight zero to their respective coordinate hyperplanes and weight $-1$ to the remaining direction agrees through degree $d-1$. Every shorter basis word omits some letter. The degree-$d$ determinant distinguishes the two observations.

**Missing support.** Theorem 3 also holds if some directions have weight $-\infty$ and every flag has nonzero support, the span of its finite-weight directions. For a winner $F$ with support $S$ of dimension $r$, use an alternating $r$-form nonzero on $S$ in place of $\Delta$. The exposing score and the determinant score at $F$ are finite. For a singleton choose $T$ nonzero on its support. A tie on $U$ still implies $b_G(W)\le b_F(W)$ for every $W$. Indeed, if this fails, $b_G(W)$ is finite and the score of $G$ on $U^{\otimes l}\otimes W$ beats $F$ for every $l$ and the other finitely many alternatives for large $l$, including when $b_F(W)=-\infty$. Thus the support of $G$ lies in $S$. The tie forces its $r$-form score to be finite, so the supports agree. The preceding weight argument now applies inside $S$.
