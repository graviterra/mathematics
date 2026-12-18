# Replacing conflicting readings by one common set of heights

[Stabilization question](README.md) · [The twelve labels](rigid.md) · [Arbitrary prescribed equations](universality.md) · [Exclusion for every denominator](full.md)

This written result allows any number of overlapping supports. The common coordinates are chosen from the multiplicities alone. In particular the obstruction that forces a square root of $-3$ no longer enters the construction.

The [localized lifting theorem](balance.md) combines the construction here with the later geometric exclusions. It removes the deficiency assumption below when two coordinates remain free and each center carries at most two labels.

## The projected geometry

Consider a rational projection with finitely many distinct sites, each carrying one or more labels. Divide the sites into corners and marked centers. For each center $q$ specify an affinely independent set $S_q$ of at least two corners and positive integers $b_{qv}$ of gcd one such that
$$
q=\frac{1}{m_q}\sum_{v\in S_q} b_{qv} v,\qquad m_q=\sum_{v\in S_q}b_{qv}.
$$
The different sets $S_q$ may intersect arbitrarily. We require the following localization property.

> Whenever a strictly positive average agrees with a signed integer affine combination on the same projected support, either the support lies over a single site, or the common mean is a specified center $q$ and the support uses only that center and corners in $S_q$.

Here a support is a set of labels. The second alternative in fact requires at least one label over **every** site in $\{q\}\cup S_q$. To see this, let the signed total at the center be $z_q$. Affine independence forces the signed mass over $v$ to be $(1-z_q)b_{qv}/m_q$. Thus $m_q$ divides $1-z_q$, by the gcd assumption. In particular $z_q\ne 0$, and all signed corner totals are integer multiples of the corresponding $b_{qv}$ with the same multiplier. Likewise the positive masses at the corners, after conditioning on being at a corner, must be $b_{qv}/m_q$. This proves the claim. It also gives a direct way to check the localization hypothesis by enumerating projected comparisons as in the [finite test](quotient.md).

## A construction using one last coordinate

Fix any rational hollow set $C$ in dimension $e-1$. For example take $C=\{0,1\}^{e-1}$. Distribute the labels at each corner among the values $c\in C$, with at most two per value. The **same** distribution must be used at a corner in every incident set. A value $c$ gives a capacity at each center $q$ as follows.

* If any corner in $S_q$ has no label of value $c$, give capacity two.
* Otherwise put
$$
d(q,c)=\sum_{v\in S_q\ \text{with exactly one label of value }c} b_{qv}
$$
and give capacity $\min(2,d(q,c))$.

**Theorem.** If the population at each center is at most the sum of its capacities, the entire projected configuration has a rational hollow lift by $e$ coordinates.

**Proof.** Use $c$ for the first $e-1$ coordinates. For each center independently, distribute its labels among these same values up to the capacities. Use the following last coordinates.

1. At a corner use 0 for a singleton of value $c$ and $0,1$ for two labels of that value.
2. At a center with some missing corner at this value, use 0 or $0,1$ according to multiplicity.
3. At a center with all corners present and exactly one center label of this value, use 1.
4. At a center with all corners present and two center labels of this value, use $-1/m_q,1-1/m_q$.

In a forbidden comparison, hollowness of $C$ forces a single value $c$, by grouping the coefficients with the same value. At a single projected site the remaining one or two heights are hollow. In a comparison involving several sites the preceding observation forces every corner and the center to occur. Thus case 2 is excluded. In case 3 at least one singleton corner contributes 0 and the center contributes 1. A strictly positive average using both binary values cannot be an integer.

In case 4 add $1/m_q$ to all the last coordinates on this support. The shifted center heights are 0 and 1. Every signed representation of the projected mean gives an **integer** shifted last coordinate. Indeed the corner heights before shifting are integral and the signed total at corners is divisible by $m_q$. The strictly positive conditional mean of the shifted corner heights belongs to
$$
\left[\frac{1}{m_q},\frac{m_q-d(q,c)+1}{m_q}\right]\subset(0,1).
$$
This follows because the singleton corners contribute zero before shifting and $d(q,c)\ge2$. Mixing in the center labels cannot reach an endpoint. This contradiction proves the result. $\square$

## Two free coordinates and centers of size at most two

Here is a case in which the original algebraic configuration itself guarantees the needed capacity.

**Theorem.** Assume the projected geometry above, with at most four labels per corner and at most two per center. Suppose there exists an admissible lift over $\overline{\mathbb Q}$ by two coordinates, in the [sense of the main note](README.md#what-must-be-proved). For each center $q$ let $J_q$ consist of all labels over $q$ and $S_q$. If every corner in $S_q$ has at least three labels, assume the restriction to $J_q$ has deficiency one. Then a rational hollow lift exists in the same dimension, preserving the projection. There is no bound on the number of centers, and no condition on their cross-ratios.

In fact the deficiency-one condition is only needed when the weighted number of triple corners is less than the population at the center. The complementary case of deficiency zero is not covered by the necessity argument below.

### An elementary restriction with one free coordinate

First consider a center and its corners with at most one additional independent coordinate beyond the projection over $\overline{\mathbb Q}$. Assume admissibility, at least one label at each site and at most two at each. Let $r\in\{1,2\}$ be the center population. Then
$$
r\le\sum_{\text{singleton corners }v}b_{qv}. \tag{1}
$$

To prove this, use a positive representation of $q$ placing positive mass on every label, obtained by mixing its corner representation with a positive distribution over its own labels. One label at $q$ gives the signed representation. A rational-valued row beyond the projection is therefore necessary on this full support. It accounts for the only additional dimension, so on this support all rows have a rational basis consisting of the projection and this last row. In particular any comparison on a subset agreeing on these rows violates admissibility. Heights at a doubled site must differ, by the pair test.

Write $m=m_q$, $b_v=b_{qv}$. Subtract the lower height at the center from the height row and denote the minimum at each corner by $a_v$. The group of signed heights above the mean $q$ is generated over $\mathbb Z$ by $\sum_v b_v a_v$ and all differences of heights within a site. This follows from the signed mass formula above. Conversely each difference can be added with arbitrary integer coefficient, and taking $b_v$ copies of each corner minimum and $1-m$ copies of the center minimum realizes the other generator. This rational group is cyclic and nonzero, since otherwise the row would be affine on the projection. Rescale positively so the group is $\mathbb Z$.

The possible heights of positive averages with mean $q$ using **all** labels form the open interval between the smallest and largest of the following endpoints,

* the center heights,
* the minimum and maximum weighted corner averages with weights $b_v/m$.

Indeed allowing zero coefficients gives the closed interval by the mass formula. Mixing an all-positive representation into each extremizer gives every interior value with all weights positive. The interval is nondegenerate by independence of the last row. Its interior contains no integer by admissibility. Since one center height equals zero, the interval has length at most one. Every doubled corner contributes at least $b_v/m$ to the difference of the corner endpoints.

If $r=1$ and there are no singleton corners, the corner endpoints are a unit apart, and one equals the center height zero. Choose those endpoint labels, one per corner, and the center label. Their positive average can match the center itself, which is forbidden. If $r=2$, the center heights are necessarily 0 and 1. The corner endpoints are multiples of $1/m$ and must be strictly inside $(0,1)$, since equality at either end again contradicts admissibility on a subset. The corner width is then at most $1-2/m$, proving (1).

### Two applications of the interval argument

Fix a center $q$ whose incident corners each have three or four labels, with $J_q$ of deficiency one. The heights within each such corner span the full affine plane. Otherwise the corner would have affine dimension at most one, which supports at most two admissible labels. For an elementary proof, three distinct labels on a line would require a nonconstant rational row there by admissibility, and hence have rational coordinates on that line. The middle label would then violate the positive and signed test.

It follows that $J_q$ has two extra coordinate dimensions and precisely one additional rational-valued row $h$ modulo the projection. This row is nonconstant on each corner. Normalize it as above, using its minimum at the center, the group of signed heights above $q$ and a positive scaling. The open interval of all-positive heights again contains no integer, since the projection and $h$ span all rational-valued rows on $J_q$. The same width estimate now forces **every** corner to have range exactly one. All differences within a site are integral after normalization. The two corner endpoints are consecutive integers and all center heights are at those endpoints.

Subtract the affine function on $S_q$ taking the corner minima as values. At $q$ this function gives the lower weighted corner endpoint. The new row is binary on $J_q$. At a corner the two levels hold at most two labels each, since each lies on an affine line in the height plane. A four-label corner therefore splits $2+2$ and a triple splits $2+1$.

On each level that contains a center label, every corner occurs, and the row space has at most one additional dimension beyond the projection. Apply (1) there. Summing over levels gives
$$
\#\{\text{labels at }q\}\ \le\
\sum_{\text{triple corners }v\in S_q} b_{qv}. \tag{2}
$$
Indeed a triple contributes its singleton weight to only one level and a full corner contributes none.

### One common choice of heights

Use the two values $0,1$ in the first coordinate and the following corner populations.

| Total | At 0 | At 1 |
|---:|---:|---:|
| 1 | 1 | 0 |
| 2 | 1 | 1 |
| 3 | 1 | 2 |
| 4 | 2 | 2 |

Any corner of size one gives capacity two at value 1. Any corner of size two gives at least one unit of capacity at both values, unless an absent corner already gives two. Otherwise all corners have size three or four and (2) gives the entire required capacity at value 0. The construction proves the theorem. $\square$

## Application to the two obstructions

* In [the twelve-label example and its extensions](rigid.md) the center weights are uniform, each center has one label, and corners have one or two labels. The base-coordinate argument there supplies localization. The construction works even when every center is doubled.
* In the [polynomial encoding](universality.md) temporarily project onto the simplex coordinates alone. Step 2 there supplies localization, and the vertices of each support face are affinely independent. The original corners are doubled and the private corners are single. Each center is single. The replacement theorem applies, and one can even keep the prescribed extra global row $z$, since adding a rational row preserves hollowness. The direct one-coordinate replacement in that note is sharper for that family.

At this stage a failure satisfying this localization and the population bounds would require a deficiency-zero restriction at a center where (2) fails. This possibility is eliminated by the [full-site argument](full.md) and the [double-center argument](balance.md). General projections can also have several interacting centers on one support or larger center populations.

## Excluding centers over full corners

Here are two restrictions that also apply to deficiency-zero supports. Neither uses localization or affine independence. Call a site **full** if it has at least four labels. Suppose an admissible lift with two free coordinates contains distinct rational sites $q,v_1,\ldots,v_t$ with $v_j$ full and
$$
q=\sum_{j=1}^t\frac{b_j}{m}v_j,\qquad
b_j\in\mathbb Z_{>0},\qquad \sum_j b_j=m.
$$

**Theorem.**

1. The site $q$ has at most one label, for every $m$.
2. If $m\in\{2,3,4,6\}$, even a single label at $q$ is impossible.

In particular a site with at least two labels cannot lie in the convex hull of other full sites. For rational sites any such membership has a rational convex representation, for instance by taking one of minimal support, which is affinely independent.

### Reduction and the two-label case

Work over a number field containing all coordinates. We can enlarge it by any fixed finite extension, including the $m$-th roots of unity, and take arbitrarily large primes $p$ splitting completely there. For example take a Galois closure, choose an integral primitive element and use primes dividing values of its minimal polynomial, outside its discriminant. There are infinitely many such primes. Indeed after an integer translation assume the polynomial has nonzero constant term $a$. If only primes dividing $M$ occurred, its value at $aMk$ divided by $a$ would be an integer congruent to 1 modulo $M$ and unbounded in absolute value. A root modulo an unramified prime outside the discriminant gives complete splitting in this Galois extension.

At all sufficiently large such primes the reduced labels have only constant zero sums of length $p$. To see this, on every support $J$ take a basis of the saturated lattice $B_J\cap\mathbb Z^J$ from the [admissibility test](README.md#what-must-be-proved). Express each row in the given coordinates and the constant row, enlarging the field if needed. There are finitely many denominators to exclude. In a mixed zero sum the positive frequencies on its support, divided by $p$, pair integrally with every such row. Extending the lattice basis to an integral basis gives the forbidden signed representation.

Choose four heights $A_j$ at each $v_j$. No three of them are collinear by the three-label argument above. This persists at good primes, as does distinctness of the labels at $q$. Take one occurrence of $q$ and
$$
k_j=\frac{(p-1)b_j}{m}
$$
occurrences of $v_j$. These $p$ positions always sum to zero in the projection. The [planar sum theorem](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/reflections-2026-12-16/plane/README.md#two-directions-with-arbitrary-shapes) says that $p-1$ independent choices from four-point sets in general position in the plane miss at most one target. With two choices at $q$ we can therefore make the two height sums zero as well. This proves part 1.

### A coefficient for the one-label case

For each $A_j$ choose nonzero affine dependence weights $\lambda_v$ and write
$$
Q_j(X,Y)=\frac12\sum_{v\in A_j}\lambda_v(v_1X+v_2Y)^2,\qquad
F(X,Y)=\prod_j Q_j(X,Y)^{b_j}.
$$
Each quadratic has two simple projective roots. Indeed, in coordinates where the four points are $0,e_1,e_2,(a,b)$, the weights can be taken to be $a+b-1,-a,-b,1$. The matrix of twice the quadratic has determinant $ab(1-a-b)\ne0$. Translation leaves the quadratic unchanged by the moment conditions.

If the $p-1$ choices miss a target $u$, sum the indicator
$$
\prod_{\nu=1}^2\left(1-\left(\sum_{\rm slots} v_\nu-u_\nu\right)^{p-1}\right)
$$
against the product of the weights. Each slot requires degree at least two, since the weights annihilate constants and linear forms. The total degree is at most $2(p-1)$, so only the top term with degree precisely two at every slot contributes. By the multinomial formula the weighted sum equals
$$
((p-1)!)^2 [X^{p-1}Y^{p-1}] F(X,Y)^{(p-1)/m}. \tag{3}
$$
It must vanish. This is the coefficient test in the planar sum argument. It holds in any linear coordinates on the height plane.

Every root of $F$ has multiplicity at most $m$. If one has multiplicity $m$, move it to infinity by a linear change over a fixed extension. Then $F(z,1)$ has degree $m$, so (3) is nonzero at every sufficiently large split prime. Otherwise choose coordinates with all roots finite. Discarding a nonzero scalar, write
$$
f(z)=F(z,1)=\prod_{i=1}^s(z-a_i)^{n_i},\qquad
0<n_i<m,\quad \sum_i n_i=2m
$$
with distinct $a_i$. Dividing $m$ and the $n_i$ by their common gcd leaves $f^{(p-1)/m}$ unchanged if $f$ is replaced by the corresponding root. Hence assume $\gcd(m,n_1,\ldots,n_s)=1$. In fact part 2 only requires that **this reduced denominator** be in $\{2,3,4,6\}$.

### A split-prime coefficient lemma

**Lemma.** With the preceding normalization and $m\in\{2,3,4,6\}$, there is a fixed number field containing the data such that at all sufficiently large completely split primes
$$
[z^{p-1}] f(z)^{(p-1)/m}\ne0\pmod p. \tag{4}
$$

**Proof.** Put $n=s-2\ge1$. Let $C$ be the smooth projective normalization of $y^m=f(z)$. It is geometrically connected. Over an algebraic closure the base function field contains all $m$-th roots of unity, so the extension by $y$ is Galois with group a subgroup of $\mu_m$. If its degree were $d<m$, then $y^d$ would belong to the base field and $m/d$ would divide every $n_i$. This argument works in every good characteristic prime to $m$.

The point at infinity is unramified and split, using $y/z^2$ as the scaled variable. Write $g_i=\gcd(m,n_i)$. Above $a_i$ the variable
$$
w=y^{m/g_i}/(z-a_i)^{n_i/g_i}
$$
satisfies $w^{g_i}=\prod_{h\ne i}(z-a_h)^{n_h}$. This first cover is unramified at $a_i$, and the remaining extension is totally ramified there since $m/g_i$ and $n_i/g_i$ are coprime. Thus there are $g_i$ geometric points there, with residue fields given by the displayed equation at $a_i$. Riemann–Hurwitz gives
$$
2g=2-2m+\sum_i(m-g_i),\qquad g=\operatorname{genus}(C).
$$

Choose a fixed auxiliary prime $\ell>n^2$ prime to $m$. Enlarge the number field to contain $\mu_m,\mu_\ell$, all $a_i$ and the coordinates of all $\ell$-torsion points of the Jacobian of $C$. Outside finitely many primes the curve and its Jacobian have good reduction, the $a_i$ stay distinct and the torsion points stay distinct, since the $\ell$-torsion is finite étale away from $\ell$ and bad reduction. At a completely split prime the full $\ell$-torsion is therefore rational over $\mathbb F_p$.

Use the classical [Weil theorem for curves and their Jacobians, Milne §11](https://www.jmilne.org/math/xnotes/JVs.pdf#page=35), also over all extensions of $\mathbb F_p$. The polynomial
$$
P(T)=\exp\left(\sum_{r\ge1}
(\#C(\mathbb F_{p^r})-1-p^r)\frac{T^r}{r}\right)
=\det(1-T\,{\rm Frob}_p\mid T_\ell{\rm Jac}(C))
$$
has degree $2g$ and reciprocal roots of complex absolute value $\sqrt p$. Also $P(T)\equiv(1-T)^{2g}\pmod\ell$ by the chosen torsion field.

Fix the prime $\mathfrak p$ of $\mathcal O=\mathbb Z[\zeta_m]$ induced by reduction. Let $\chi$ be the character on $\mathbb F_p^\times$ with values in $\mu_m$ reducing to $x\mapsto x^{(p-1)/m}$ there. Put $\chi_r=\chi\circ\operatorname{Norm}_{\mathbb F_{p^r}/\mathbb F_p}$. Extend nontrivial characters by zero at zero. For $1\le j<m$ set
$$
I_j=\{i:m\nmid jn_i\},\quad s_j=|I_j|,\quad
S_{j,r}=1+\sum_{z\in\mathbb F_{p^r}}\prod_{i\in I_j}\chi_r^{jn_i}(z-a_i).
$$
We have $s_j\ge2$, since the gcd excludes zero and $\sum n_i=2m$ excludes one. Counting $m$-th roots by characters gives
$$
\#C(\mathbb F_{p^r})=1+p^r+\sum_{j=1}^{m-1}S_{j,r}.
$$
At $a_i$ the contributing indices, including the trivial character, are exactly the multiples of $m/g_i$. They count the roots of the equation for $w$ above. Infinity accounts for the initial 1 in each $S_{j,r}$.

Write $L_j(T)=\exp(\sum_{r\ge1}S_{j,r}T^r/r)$. Hence $\prod_jL_j=P$. To verify that each factor is a polynomial over $\mathcal O$, use the identity
$$
(1-T)L_j(T)=\sum_{H\ {\rm monic\ in}\ \mathbb F_p[z]}
\prod_{i\in I_j}\chi^{jn_i}(H(a_i))\,T^{\deg H}. \tag{5}
$$
Indeed the right side factors over monic irreducibles by multiplicativity. For $H$ irreducible of degree $d$ and $z_0$ a root, the norm of $z_0-a_i$ is $(-1)^dH(a_i)$. The signs cancel since $\sum_{i\in I_j}jn_i$ is divisible by $m$. In the logarithm each $d\mid r$ thus contributes the terms from the $d$ conjugate roots divided by $r$, with the character raised to the $r/d$ power. This gives (5).

The coefficients on the right vanish in degrees at least $s_j$ by independent evaluation at the $s_j$ points and character orthogonality. The remaining coefficients sum to zero too. Multiplying this sum by $p-1$ gives the sum over all nonzero polynomials of degree below $s_j$, since scaling by a nonzero constant leaves the product unchanged. The zero polynomial contributes zero, and interpolation again gives independent values. Hence $\deg L_j\le s_j-2$. The sum of these bounds is $2g$ by the genus formula, so all are equalities.

In particular $L_1$ has degree $n$. Write
$$
L_1(T)=\prod_{i=1}^n(1-\alpha_i T),\qquad
A=[T]L_1=S_{1,1}=-\sum_i\alpha_i,\qquad B=[T^n]L_1 .
$$
Each $|\alpha_i|=\sqrt p$. Modulo every prime above $\ell$, $L_1$ reduces to $(1-T)^n$, because the product has only root 1 and retains its full degree. Thus $A$ and its complex conjugate $\bar A$ both reduce to $-n$ there. At $\mathfrak p$ we have
$$
A\equiv 1+\sum_{z\in\mathbb F_p}f(z)^{(p-1)/m}
=-[z^{p-1}]f(z)^{(p-1)/m}.
$$
Indeed only positive multiples of $p-1$ contribute to the power sum, and the monic term of degree $2(p-1)$ cancels the initial 1.

Suppose (4) fails. The restriction on $m$ now matters. The cyclotomic field is rational or imaginary quadratic, so $A\bar A\in\mathbb Z$ and $\mathfrak p\mid A$ implies $p\mid A\bar A$. We obtain
$$
0\le\frac{A\bar A}{p}\le n^2,\qquad
\frac{A\bar A}{p}\equiv n^2\pmod\ell,
$$
using $p\equiv1\pmod\ell$. Since $\ell>n^2$, equality holds at the upper bound. Equality in the triangle inequality forces all $\alpha_i$ equal, and hence $B=(A/n)^n$.

Finally $\bar B$ always vanishes modulo $\mathfrak p$. By conjugating the coefficient of degree $s-1$ in (5) for $j=1$, we have
$$
-\bar B\equiv
\sum_{\substack{H\ {\rm monic}\\\deg H=s-1}}
\prod_{i=1}^s H(a_i)^{(m-n_i)(p-1)/m}\pmod{\mathfrak p}.
$$
The summand has total degree at most $(s-2)(p-1)$ in the $s-1$ free coefficients of $H$. Every monomial sums to zero, since a nonzero power sum would require a positive multiple of $p-1$ in each variable. Thus $\mathfrak p\mid\bar A$ as well, by $B=(A/n)^n$ and $p>n$. This would give $\mathfrak p^2\mid n^2p$, impossible at an unramified prime above $p>n$. This proves the lemma. $\square$

By (3) and (4) every target is attained, in particular the negative of the chosen height at $q$. The resulting mixed zero sum proves part 2 of the theorem. $\square$

### Consequence for the common construction

Return to the localized geometry with at most two labels per center and four per corner. If all center denominators are in $\{2,3,4,6\}$, the common construction works unless some center with two labels has precisely one triple corner of weight one, all its other corners full, and deficiency zero on $J_q$. Indeed all-full supports have just been excluded. A positive weighted number of triples below the center population must equal one, and (2) excludes deficiency one in that case. The next two sections and the [completion of the argument](full.md) remove the denominator restriction by a separate method. These results give no general replacement for interacting centers on a common support or for arbitrary projection geometry.

## An arbitrary-denominator test using a block of choices

Continue with full corners, two free coordinates and one label at the center. Suppose one of the four-point sets contains two parallel segments covering its points, and their directed lengths have ratio
$$
r\notin\{\pm1,\pm2,\pm1/2\}.
$$
Then a label at the center is impossible for **every** $m$. The ratios are taken in the field of definition of the heights. Neither localization nor a rational basis for the heights is needed for this test.

**Proof.** After an affine change within this set for counting purposes, write the two segments as $(0,0),(0,1)$ and $(1,0),(1,r)$. For a fixed positive integer $k$, the $k$-fold sum contains a vertical line of at least $2k+2$ points for some choice of $k$.

* If $r$ is irrational, take $k=6$ and three copies of each segment. The 16 values $i+rj$ with $0\le i,j\le3$ are distinct.
* Otherwise reverse and interchange the segments and rescale to lengths $a,b$ with $0<a<b$ coprime and $b\ge3$. Take $b-1$ copies of the first and $h$ of the second. The values $i a+j b$ for $0\le i<b$, $0\le j\le h$ are distinct by reduction modulo $b$. There are $b(h+1)$ of them, exceeding $2k+1$ for $k=b-1+h$ and $h$ large.

Fix this block once and for all. The distinct points remain distinct at large split primes. Choose common coordinates on the whole height plane in which their line is vertical. By univariate interpolation the block admits weights of either order $2k$ or $2k+1$ with leading form respectively $Y^{2k}$ or $Y^{2k+1}$. Explicitly, for order $d$ use $d+1$ distinct ordinates, impose zero moments below $d$ and moment $d!$ in degree $d$, and choose one representation of each point by its $k$ summands. The abscissa is fixed, so these are also the required bivariate moments.

There are $k_j$ copies of each set as above, enough for the fixed block at large $p$. For every remaining slot $i$ let $f_i(z)=Q_i(z,1)$ and put $P=\prod_i f_i$, $P_i=P/f_i$. Each $f_i$ has degree one or two and simple roots. Unless all the quadratics vanish at infinity, at least one type occurs a number growing linearly with $p$ and has degree two. Thus $\deg P\ge p-1$ for large $p$. The common-root case was already settled by (3).

A missing target now forces
$$
[z^{p-1}]P=0,\qquad
[z^{p-1}]P_i=[z^{p-2}]P_i=0\quad\text{for every }i.
$$
Use the order-$2k$ block first. Then use order $2k+1$ and replace the weights in slot $i$ by order-one weights with leading form $X$ or $Y$, possible since its points span the plane. In all cases total order is $2(p-1)$, so the same multinomial argument applies.

For clarity, the [planar derivative argument](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/reflections-2026-12-16/plane/README.md#the-impossible-derivative) still applies with the block removed. Write $P=z^p A+B$ with $\deg B<p$. The first vanishing and the degree bound force $A\ne0$. The low part of $P_i$ has degree at most $p-3$, so multiplying it by $f_i$ cannot reach degree $p$. Thus $f_i\mid A$ for every $i$, giving $P\mid AP'$ by the product rule. Hence $P$ divides $AP'-A'P=AB'-A'B$ of strictly smaller degree, so the latter vanishes. Cancelling the gcd of $A,B$ shows their ratio is constant, since coprime polynomials with zero Wronskian divide their own derivatives and have degrees below $p$. This includes $B=0$. Then $P=(z^p+c)A$ has a root of multiplicity at least $p$, impossible with fewer than $p$ simple-rooted factors. $\square$

### Which shapes need this test?

On a deficiency-zero restriction with rational projection the local row space has a rational basis. A full corner spans the two height dimensions, so we can choose a common invertible linear change of the heights, plus an affine function of the projection, making them rational on this restriction. At a single corner every choice of four labels is then a hollow planar quadrilateral. Indeed the pair and triple tests give distinct points and no three collinear. An interior fourth point would violate the comparison test, as would an interior point in the affine lattice generated by the four vertices.

Such a quadrilateral has a pair of parallel opposite sides. Here is a direct verification in its own affine lattice. A diagonal is primitive, since its open segment is interior. Choose it as the segment from $(0,0)$ to $(1,0)$ and write the other vertices as $(a,b),(c,-d)$ with $b,d>0$. The upper triangle has no interior lattice point. By Pick's formula the other two edge lengths in lattice units satisfy
$$
u=\gcd(a,b),\qquad v=\gcd(a-1,b),\qquad u+v=b+1.
$$
They are coprime divisors of $b$, so $uv\le b$ and $(u-1)(v-1)\le0$. Hence $a=hb+\epsilon$ with $\epsilon\in\{0,1\}$. Likewise $c=ld+\delta$ with $\delta\in\{0,1\}$. The second diagonal crosses the first in its interior, giving
$$
0<bd(h+l)+d\epsilon+b\delta<b+d.
$$
If $\epsilon\ne\delta$, this forces $h+l=0$ and the edges from the respective diagonal endpoints $\epsilon,\delta$ are parallel. If $\epsilon=\delta$, reflect the horizontal coordinate about $1/2$ if needed to take both zero. Then $h+l=1$ and $\min(b,d)=1$. If $b=1$, rewrite $a=(h-1)b+1$ and apply the unequal case. If $d=1$, do the same with $c$. This proves the claim.

Consequently, for arbitrary denominators a deficiency-zero example surviving the block test can use only parallelograms and trapezoids with side ratio two among its full corners.

## The exceptional side ratio two

Assume each full corner under consideration supplies either a parallelogram or a trapezoid with parallel side lengths in ratio two, and at least one supplies a trapezoid of the second kind. We prove the following reduction to a common set of directions, for arbitrary $m$.

**Proposition.** Choose a sufficiently large completely split prime with $p\equiv1\pmod{2m}$, and suppose a target is missing from the sum of the $p-1$ four-point choices. After a common linear change of coordinates and individual translations, every trapezoid must equal
$$
A=\{(0,\pm1),(1,\pm2)\},
$$
and the two sides of each parallelogram must be parallel to two of $(0,1),(1,1),(1,-1)$. The quadratics have exactly four distinct projective roots. Moreover, with $P$ the product of the $p-1$ quadratics and $R$ the rational form defined below, the identity
$$
PR+D_A P=0,\qquad D_A=\frac{X^2-Y^2}{2}\frac{\partial}{\partial X} \tag{6}
$$
holds in these coordinates.

**Proof.** A common projective root of all quadratics is already excluded by (3). If there are precisely three roots, put them at $0,1,\infty$. The product at $Y=1$ is up to scale $z^a(z-1)^b$, where $a,b<p-1$ and $a+b>p-1$. Its coefficient of degree $p-1$ is nonzero by the binomial formula. With at most two distinct roots there must be a common root. Hence assume at least four.

Use one trapezoid as $A$ and choose the common coordinates accordingly. For each slot $i$ with height set $A_i$ and affine dependence weights $\lambda_{iv}$ write
$$
Q_i=\frac12\sum_{v\in A_i}\lambda_{iv}(v_1X+v_2Y)^2,\qquad
T_i=\frac16\sum_{v\in A_i}\lambda_{iv}(v_1X+v_2Y)^3.
$$
For the missing target $u$, put
$$
P=\prod_i Q_i,\qquad
R=\sum_i\frac{T_i}{Q_i}-u_1 X-u_2Y .
$$
The product $PR$ is a polynomial. Translating any slot by $v$ adds $(v_1X+v_2Y)Q_i$ to $T_i$ and adds $v$ to $u$, leaving $R$ unchanged. One may therefore normalize each trapezoid by translation and center each parallelogram separately. A linear change acts by substitution on all forms.

For $A$ choose weights $-1/2,1/2$ at $(0,1),(0,-1)$ and $1/4,-1/4$ at $(1,2),(1,-2)$. Direct expansion gives
$$
Q_A=XY,\qquad T_A=(X^2Y+Y^3)/2.
$$
Let $K$ be the smaller of the number of occurrences of this type of slot and $(p-3)/2$. This grows linearly with $p$. Take any $1\le k\le K$. In the sum of $k$ copies of $A$ choose the short segment once and the long segment $k-1$ times. This gives $2k$ distinct points on the line with abscissa $k-1$, with ordinates
$$
-(2k-1),-(2k-3),\ldots,2k-3,2k-1 .
$$
The ordinates are distinct modulo $p$ because $2k<p$ and the step two is invertible. Put weights on the points annihilating all vertical moments below $2k-1$ and with moment $(2k-1)!$ there. The unique such weights are antisymmetric by reflection, so the vertical moment in degree $2k$ is zero. Consequently the leading form and the form one degree higher are
$$
Y^{2k-1},\qquad (k-1)XY^{2k-1}.
$$

The total order of this block and the remaining quadratic slots is $2p-3$. In the weighted indicator calculation one further degree is required. It can come from the next moment in a slot or from $-u$ in the expansion of the target term. More explicitly, treat $-u$ as a fixed slot of order zero and take the degree $2p-2$ part of the product of the moment expansions. Its central coefficient times $((p-1)!)^2$ is the weighted indicator sum, since the two lower terms of degree $p-1$ and the constant term are killed. Setting $Y=1$ and writing $z=X$, we get
$$
[z^{p-1+k}]\,P\left(R-k\frac{z^2+1}{2z}+(k-1)z\right)=0. \tag{7}
$$
Here removing the original $k$ quadratics divides $P$ by $z^k$. At $d=p-1+k$ the coefficient of $(z^2-1)P'/2$ is
$$
\frac{k-2}{2}[z^{d-1}]P-\frac{k}{2}[z^{d+1}]P,
$$
so (7) says that $H=PR+(z^2-1)P'/2$ has zero coefficients from degree $p$ through $p+K-1$.

We justify why this gap forces $H=0$. Write the finite roots of $P$ as $a_i$ with multiplicities $m_i$. Each multiplicity, including the one at infinity, is at most $(1-1/m)(p-1)$ because there is no common root. The number of distinct roots is bounded independently of $p$. Every term of $H$ is divisible by
$$
P_*=\prod_i (z-a_i)^{m_i-1}.
$$
Indeed the quadratics have only simple roots. Also $\deg H\le\deg P+2$ in this chart, since every $Q_i(z,1)$ has degree at least one and each $T_i(z,1)$ has degree at most three.

Suppose $H\ne0$. The bound $\deg H\le\deg P+2$ implies that $H/P_*$ has bounded degree. Thus $H$ has boundedly many distinct roots, each of multiplicity below $p$ for large $p$, and $\deg H\ge\deg P_*>p$. Over a splitting field let $U$ be the product of its distinct monic linear factors. Then $U H'=V H$ for a polynomial $V$ of degree below $\deg U$, by the product rule. Write $H=B+z^p C$ with $\deg B<p$. The gap gives $z^K\mid C$. In the equation
$$
UB'-VB=-z^p(UC'-VC)
$$
the left side has degree at most $p-2+\deg U$, and the right side has order at least $p+K-1$ at zero. Thus both vanish for $p$ large. Every nonzero polynomial solution of this equation $UF'=VF$ has at each root of $H$ a multiplicity congruent modulo $p$ to the multiplicity in $H$, by comparing the residues of $F'/F$ and $H'/H$. Since the latter multiplicities are below $p$, each solution has degree at least $\deg H$. Neither $B$ nor $C$ can do so. This contradiction proves (6) after homogenization.

For any second trapezoid $B$ choose its own independent linear forms $X_B,Y_B$ in which it has the displayed shape of $A$. Let $D_B$ be the derivation with $D_B X_B=(X_B^2-Y_B^2)/2$ and $D_B Y_B=0$. The preceding argument applies in this chart too. Subtracting the two versions of (6) gives $(D_A-D_B)P=0$. Write $D=D_A-D_B$. Every linear factor $L$ of $P$ must divide $DL$, since its multiplicity is nonzero modulo $p$. Therefore each such $L$ divides the binary cubic $X\,DY-Y\,DX$. There are at least four distinct factors, so the cubic vanishes. It follows that $D=M(X\partial_X+Y\partial_Y)$ for a linear form $M$. Now $DP=2(p-1)MP=0$ gives $M=0$.

Thus $D_B=D_A$. Taking divergence, invariant under a constant linear change of coordinates by conjugacy of the Jacobian matrices, gives $X_B=X$. Evaluating the derivations at this form gives $Y_B^2=Y^2$, as required. Finally the trapezoids contribute only factors $X,Y$ to $P$, and $R$ has no pole except possibly at $X=0$, since the centered parallelograms have zero cubic moments. At any other factor $L$ of a parallelogram, (6) forces $L\mid D_A L$ by its multiplicity. The possibilities are $Y,X+Y,X-Y$. At $X=0$ the residue of $R$ in the chart $Y=1$ is the number of trapezoid slots divided by two. The residue of $-D_A P/P$ is half the total multiplicity of $X$. These agree and the counts are less than $p$, so no parallelogram supplies $X$. This proves the proposition. $\square$

The [final coefficient argument](full.md#the-remaining-trapezoid) excludes this remaining pattern. Together with the case of only parallelograms it shows that no projected site can lie in the convex hull of other full sites.
