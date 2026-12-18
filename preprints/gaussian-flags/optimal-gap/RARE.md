# The exact two-level infimum is ½

**Graviterra · Research with ChatGPT Astra · 18 December 2026**

Let $D$ be the largest mean squared change of total score between any two binary frames on the same side, taking both the original and dual sides into account. Consider the [finite signed rational model](../nested-geometry/CRITERION.md) with a common centered, variance-one, **two-level** score law and exact independence for all matrix constructions on complementary blocks. The two scores and their probabilities may vary between models.

**Theorem.** The infimum of $D$ over these models is $1/2$. The [four-comparison inequality](POLAR.md) gives the lower bound for every fixed bias. We prove the reverse bound below. This construction varies the bias. Whether one finite two-level model attains equality is open.

The idea is to give each reading four opportunities to switch from low to high. As the switches become rare, the part of the space in which exactly one switch fires accounts for almost all the variance. On that part the only comparison is between two hyperplanes or two lines in dimension thirteen.

## One finite space for each integer m ≥ 14

Take the [four-direction incidence matrices](lean/TetraStereo/Combinatorics/FourDirections.lean) on $V=\mathbb Q^{13}$. Write $A_a$ for the four-space at a positive point $a$ and $W_u$ for the nine-space annihilated by the four covectors at $u$. The [incidence checks](lean/TetraStereo/Combinatorics/FourDirections.lean#L100) give

$$
 u(a)=0\ \Longrightarrow\ A_a\subset W_u,\qquad
 u(a)=1\ \Longrightarrow\ V=A_a\oplus W_u.
$$

Indeed the four-by-four pairing matrix vanishes in the first case and has determinant $1$ or $-1$ in the second. In a frame with dual functionals $u_i$ the three $A_i$ are therefore a direct sum. The intersection of the three $W_{u_i}$ is a common one-dimensional complement, by the same block diagonal pairing. Each $W_{u_i}$ consists of that line and the other two four-spaces.

For an integer $m\ge14$, put $p=1/m$, $r=1-p$ and choose a rational space $C$ of dimension $m-1$. Use the functor on spaces of a fixed dimension $d$

$$
 E_m(L)=\bigoplus_{k=0}^d \Lambda^k L\otimes C^{\otimes(d-k)},\qquad d=\dim L.
$$

Its dimension is $m^d$. At degree $k$ in $E_m(V)$ use the following two high cuts, with the whole multiplicity factor understood.

* Positive at $a$ selects the ideal $A_a\wedge\Lambda^{k-1} V$, zero at degree zero.
* Negative at $u$ selects $\Lambda^k W_u$.

For any frame use a basis adapted to its three four-spaces and the remaining line. A monomial with $k$ positions occupied has $(m-1)^{13-k}$ copies. Under uniform dimension weights its support has exactly the law of 13 independent Bernoulli selections of probability $p$. A positive high event is the OR of the four positions in its block. The negative high event on the paired axis is its complement. Thus $q=1-r^4$ is the positive high probability. For the high indicator $I$ use the score $(I-q)/\sqrt{q(1-q)}$ and its negative on the dual axis. All three positive readings are independent. The definitions of the cuts use no frame basis.

## Exact matrix independence

Fix any division into a point and its complementary plane. Write $A=A_a$ and $W=W_u$, where $u$ annihilates the plane and $u(a)=1$. The exterior decomposition of $V=A\oplus W$ identifies

$$
 E_m(V)\simeq E_m(A)\otimes E_m(W).
$$

On the part of exterior bidegree $(i,j)$ split the multiplicity tensor after $4-i$ factors, leaving $9-j$ factors. This choice can depend on the division. All the cuts in this test split by bidegree and include the entire corresponding multiplicity space.

The point ideal and its paired negative cut act on the first factor. For each plane point $b$, $A_b\subset W$, so the ideal at $b$ acts on the second factor. Every plane functional $v$ used in this division vanishes on $a$, hence $W_v=A\oplus(W_v\cap W)$ and its negative cut acts on the second factor too.

These statements persist under the prescribed local linear constructions at every matrix size. A map of arrays on one side tensors with the identity on the other. Sums, intersections, images and inverse images commute with that operation over a field, as one sees by choosing a basis on the unused factor. For the final simultaneous test, $(X\otimes F)\cap(E\otimes Y)=X\otimes Y$ for $X\le E,Y\le F$, by choosing complements. Normalized ranks multiply exactly. This is the [tensor criterion for matrix independence](../four-directions/FOUR.md#why-independence-holds-at-every-matrix-size).

## Every pair of frames, both signs

Compare the two **counts** of high events before centering and scaling. All count cuts are direct sums by exterior degree, so their intersection ranks and squared costs add by degree. There is no cross term between distinct degrees.

* At degree zero the two counts coincide.
* At degree one, a positive count is one on a 12-space and zero otherwise. Two such hyperplanes differ on at most two positions of a simultaneous basis. A negative high count is two everywhere except on the common kernel line of the frame, where it is three. Two lines again cost at most two. The raw contribution is at most $2(m-1)^{12}$ for either sign.
* Higher degrees contribute at most nine per position, since each count lies between zero and three. Their total fraction is $1-r^{13}-13pr^{12}\le78p^2$, by counting pairs of selected positions.

Centering cancels. Divide by $m^{13}$ and by the one-score variance $q(1-q)$. Hence for every pair

$$
 D_m\ \le\ \frac{2pr^{12}+9(1-r^{13}-13pr^{12})}{(1-r^4)r^4}
 \ \le\ \frac12+\frac{351}{m}.
$$

Indeed $q(1-q)\ge4pr^7\ge2p$ for $p\le1/14$, and $r^7\ge r^{12}$. This proves the upper bound on the infimum. For example at $m=100000$ the first fraction is less than $0.501723$. The ambient dimension is $10^{65}$. This is a dimension calculation, without allocating that space.

## Why this sequence does not attain the infimum

For the specified matrices the [positive line rank is nine](../four-directions/four.log). Fix its three four-spaces $A,B,C_0$. Each pair is disjoint. Use the losses in [the square argument](POLAR.md), with anchor $A$. The sum of all three ideals is the ideal of the nine-space. The middle loss is therefore $\beta=r^8-r^9=pr^8$.

The top loss $\alpha$ is the normalized dimension of the image of the intersection of the ideals of $A,B$ modulo the ideal of $C_0$. That intersection is the ideal generated by $A\wedge B$, by a basis containing bases of $A$ and $B$. In $V/C_0$ the images $A',B'$ have dimensions four, sum dimension five and intersection dimension three. Then $A'\wedge B'=\Lambda^2(A'+B')$. In a basis of the intersection completed by one exclusive direction from each space, every pair of distinct basis elements can be ordered with the first in $A'$ and the second in $B'$. Thus the surviving monomials omit the four positions of $C_0$ and occupy at least two of the five positions in $A'+B'$. This gives $\alpha=r^4(1-r^5-5pr^4)$. The positive elementary comparison has cost

$$
 \frac{2(\alpha+\beta)}{q(1-q)}=2-\frac{6pr^4}{1-r^4}>\frac12,
$$

since $1+r+r^2+r^3>4r^4$ for $0<r<1$. For $m=100000$ this value exceeds $0.5000374$. This rules out equality for this particular sequence. It leaves equality in other two-level systems undecided.

## Gaussian marginals and the limit of the conclusion

The one-block scores themselves become increasingly rare and do **not** converge to a normal law. At each $m$ take $m^2$ independent tensor copies and divide their sum by $m$. All matrix independence tests still separate by regrouping tensor factors. For each fixed frame comparison the block differences have mean zero, and a product of simultaneous bases shows that the normalized sum has the same squared cost. Each single normalized summand has absolute value at most $1/\sqrt{2m}$ by the variance estimate. The total variance is one, so the Lindeberg condition holds and the marginals tend to standard normals.

For an independent sum take a tensor product of blocks. Use the same nonnegative coefficient $\sqrt{w_i}$ on every reading in block $i$, with $\sum_i w_i=1$. The [square bound](POLAR.md) is linear in squared costs and therefore persists under independent sums with arbitrary variance weights totaling one. Consequently the infimum is also $1/2$ in this class of sums, including along sequences with normal marginal limits. The resulting sums have multiple levels. A general multilevel system need not decompose in this way.

## Verification boundary

The [multiplicities and joint law](lean/TetraStereo/Combinatorics/RareLaw.lean), [rank inequalities](lean/TetraStereo/Combinatorics/RareRanks.lean), [normalized estimate](lean/TetraStereo/Combinatorics/RareModel.lean#L74) and [limit arithmetic](lean/TetraStereo/Combinatorics/RareBound.lean#L92) are kernel checked. The incidence file uses direct integer list calculations. The exterior realization, its connection to these count and rank hypotheses, matrix independence, the strict finite comparison and the normal limit are written proofs. There is no single Lean declaration asserting existence of the exterior models or the infimum over them.
