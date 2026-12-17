# Four-face localization at 123 vertices

This is a proposed written argument, conditional on the two cited preprints. It has not been formalized. It gives the simultaneous lift in dimension three. It does not by itself exclude 123 vertices.

## Statement and inputs

Let $X$ be a rational unit configuration of size $123$, normalized in its generated affine lattice $\mathbb Z^5$. Put $P=\operatorname{conv}X$. A marked face has a nonvertex ambient lattice site in its relative interior. The carriers of a site are the inclusion-maximal marked faces containing it. Every nonvertex lattice site has a carrier, and all carriers are proper. A private site has just one carrier.

Use Peng and Wu, [rank four](https://doi.org/10.5281/zenodo.25066650), Theorem 1.1 and Lemma 2.1 for the flat caps $2,4,9,32$ in dimensions one through four. Use Wu and Peng, [arbitrary rank](https://doi.org/10.5281/zenodo.25068162), Sections 2–4 for interpolation and the marked-face contraction. In particular $X$ spans dimension five and its quartic evaluation rows are independent since $123>42$. A rank-four subset has cubic evaluation rank at least its size minus one, and full row rank if its size exceeds $20$. All subsets are unit configurations.

Select $b\le4$ distinct carriers $F_i$. Write $U_i=X\cap F_i$ and let $Q$ be a finite set of nonvertex lattice sites of $P$ such that **every** carrier of every site in $Q$ is among the selected faces. Set

$$
 T=X\cup Q,\qquad O=X\setminus\bigcup_i U_i .
$$

**Localization claim.** Every degree-four relation on $T$ vanishes on $O$ in each of the following cases.

1. $b\le3$.
2. $b=4$ and the quartic evaluation rank of $T$ is $126$.
3. $b=4$ and all sites of $Q$ are private.

Case 2 allows shared sites. In case 3 there is no independence requirement and no requirement of exactly one site per face. A minimal dependence of four private classes modulo the quartic rows of $X$ has every triple independent, so the quartic rows on $X$ together with those sites have rank 126. If these sites use fewer than four distinct carriers, case 1 already suffices.

## The contraction as a polynomial in a sum

Suppose a rational degree-four relation $h$ has a nonzero exterior entry. Work modulo a sufficiently large prime $p>5$ preserving the relevant ranks, face spans, nonparallel directions, nonzero entries, the nonincidences of vertices and faces, and the hypotheses of Wu and Peng's localization lemma. All tests are on finitely many rational data. Each nonconstant zero-sum $p$-tuple in $T$ lies entirely in a selected face.

Contract the zero-sum indicator against $p-1$ copies of $h$ to get a constant $\gamma$. At every $x\in O$ we have $\gamma=h(x)^{p-1}$. Thus $\gamma\ne0$ and all exterior entries are nonzero. The contraction against $p-2$ copies is a polynomial

$$
 B(u,v)=F(u+v),\qquad \deg F\le5.
$$

Indeed the free variables occur only through their sum in the original indicator, and each contracted slot costs at least five degrees. The rows at $x\in O$ are diagonal with nonzero entry $h(x)^{p-2}$. We use $Bz$ both for the polynomial $\sum_{v\in T}z_v F(u+v)$ and its evaluations when the meaning is clear.

Let $E$ consist of functions on $T$ affine on each $T\cap F_i$ separately. Their sums on zero-sum tuples are zero. The argument of Wu and Peng, Lemma 4.1, gives

$$
 B(hf)=\gamma f \quad(f\in E),\qquad
 \dim E\ \ge\ 123-\sum_i (|U_i|-\dim F_i-1).
$$

The affine values determined on a common face agree since its vertices span it. Let $P_j$ denote degree-at-most-$j$ evaluations on $T$. Modulo $P_2$ in the output, $B$ has rank at most $21$, since surviving monomials have degree at most two in the input. Hence

$$
 \dim E\le21+\dim(E\cap P_2)\le42. \tag{1}
$$

For $b\le3$ the lower bound is at least $123-3(32-5)=42$. Equality requires three 32-vertex carriers and $P_2\subseteq E$. On a 32-vertex facet this says that the affine functions are closed under products. They separate points, so by multiplying affine separators they give all functions there, impossible in dimension five. This proves case 1.

For case 2 assume now that $b=4$ and no nonzero quartic polynomial vanishes on $T$, where quartic means degree at most four. Let $G$ be the homogeneous degree-five part of $F$. It is **concise**, meaning $v\mapsto\partial_vG$ is injective. Indeed for a linear function $\ell$, $B(h\ell)$ has degree at most one since $h$ annihilates quartics. Its linear part comes entirely from $G$ and must be $\gamma\ell$ because $T$ affinely spans. If $\partial_vG=0$, every such linear part vanishes on $v$, forcing $v=0$.

## A small interpolation count

For points in an affine four-space let $r$ be the dimension of the space of vanishing quadratics, including lower degrees. Their cubic evaluation rank is at most $m_r$ in the following table.

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $m_r$ | 35 | 30 | 26 | 23 | 21 | 20 | 16 | 13 | 11 | 10 | 7 | 5 | 4 | 2 | 1 | 0 |

Homogenize in five variables and choose a basis with distinct leading monomials in any monomial order. Every distinct cubic obtained by multiplying a leading monomial by a variable costs a dimension, since the corresponding products have distinct leading terms. The following finite count checks the table over all $2^{15}$ subsets of quadratic monomials.

~~~python
from itertools import combinations, combinations_with_replacement

monomials = list(combinations_with_replacement(range(5), 2))
def multiples(subset):
    return {tuple(sorted((*m, j))) for m in subset for j in range(5)}

upper = [35 - min(len(multiples(s)) for s in combinations(monomials, r))
         for r in range(16)]
assert upper == [35, 30, 26, 23, 21, 20, 16, 13, 11, 10, 7, 5, 4, 2, 1, 0]
~~~

Write $u(n)=\max\{r:m_r\ge n\}$. In particular, a carrier of size $32-t$ with $0\le t\le19$ has quadratic defect at most $t/2$. This follows by using $u(32-t)$ for $t\le11$ and $u(31-t)$ for $t\ge12$, since in the latter range the cubic rows may have one dependence.

## At least 94 vertices each belong to exactly one selected face

The loss from maximal affine constraints for each face is $\delta_i=27-(|U_i|-\dim F_i-1)\ge0$. Thus

$$
 15+\sum_i\delta_i\le\dim E\le42 .
$$

At least one $\delta_i\le6$, so one face has dimension four and at least 26 vertices. Its cubic rows are independent and the table gives quadratic defect at most two. Restrictions of ambient quadratics to this hyperplane have kernel of dimension six. A quadratic in $E$ restricts there to an affine polynomial plus a vanishing quadratic. Therefore $\dim(E\cap P_2)\le6+5+2=13$. By (1), $\sum_i\delta_i\le19$. A face of dimension at most three costs at most $9-4=5$ constraints, giving $\delta_i\ge22$. Thus all four faces are facets.

Order the facets $A,B,C,D$ by increasing deficits $a\le b'\le c\le d$ from 32 vertices. Write $\Delta=a+b'+c+d\le19$. The letter $B$ for the second facet is distinguished from the operator $B$ by context. In particular $a\le4$, $b'\le6$, $c\le9$. Any two facets share at most nine vertices by the rank-three cap.

For any vector $z$ supported on $O$ annihilating affine functions, $Bz$ is a cubic vanishing on all four vertex sets, and the map from these vectors to cubics is injective by the exterior diagonal. There are at least $|O|-6$ such dimensions. We bound the space of these cubics by successive restrictions. Write $f_A,f_B,f_C,f_D$ for affine equations of the supporting hyperplanes.

* On $A$ there are at most $3+a$ dimensions since its cubic evaluations are independent. The kernel of restriction consists of multiples $f_A q$ for quadratics $q$.
* On $B$, $q$ vanishes at the at least $23-b'$ vertices outside $A$. Their cubic rows are independent because the entire second facet has at least 26 vertices. This leaves at most $u(23-b')$ dimensions on its hyperplane. The remaining kernel consists of $f_A f_B\ell$ for affine $\ell$.
* At least $14-c$ vertices of $C$ lie outside $A\cup B$. If $c\le4$ they span the third hyperplane, so $\ell$ is a multiple of $f_C$. If also $d\le4$, at least $5-d$ vertices of $D$ lie outside all three, killing that multiple. When $5\le c\le9$, at least five vertices of $C$ remain, spanning at least dimension three, so the space of possible $\ell$ has dimension at most two.

Put $w=0$ if $d\le4$, $w=1$ if $c\le4<d$, and $w=2$ otherwise. We obtain

$$
 |O|\le9+a+u(23-b')+w\le12+\Delta/2, \tag{2}
$$

with equality in the second inequality possible only when $\Delta=0$. Indeed $u(23-b')$ for $b'=0,\ldots,6$ is $3,3,4,5,5,5,5$. Thus $2u(23-b')-6\le\max(0,2b'-2)$ and is at most four. Compare this with $b'-a+c+d-2w$. When $w=0$ the latter is at least $2b'$, with equality to the former possible only at all zero deficits. When $w=1$ it is at least $2b'-1$ and at least three. When $w=2$ it is at least six.

Call an original vertex pure if it lies on exactly one of the four selected facets, regardless of membership in unselected faces. Let $Y_i$ be the pure vertices on facet $i$ and $Y$ their union. Counting the $128-\Delta$ incidences, with every nonpure covered vertex costing at least two, gives

$$
 |Y|\ \ge\ 2(123-|O|)-(128-\Delta)=118+\Delta-2|O|\ge94. \tag{3}
$$

Equality requires four 32-vertex facets.

The following continuation of the table check verifies the quadratic defect bound and the arithmetic in (2) for all 609 ordered deficit profiles.

~~~python
def u(n):
    return max(r for r, bound in enumerate(upper) if bound >= n)

assert all(2 * u(32 - t - int(t >= 12)) <= t for t in range(20))
profiles = 0
for a, b, c, d in combinations_with_replacement(range(20), 4):
    delta = a + b + c + d
    if delta > 19:
        continue
    w = 0 if d <= 4 else 1 if c <= 4 else 2
    bound = 9 + a + u(23 - b) + w
    assert 2 * bound <= 24 + delta
    assert (2 * bound == 24 + delta) == (delta == 0)
    profiles += 1
assert profiles == 609
~~~

## Tangent second derivatives

For a vector hyperplane $H$ set

$$
 r_H=\dim\operatorname{span}\{\partial_v\partial_wG:v,w\in H\}.
$$

If $H$ is the tangent direction of a selected facet $A$, then $r_H$ is at most the quadratic defect of $Y_A$ on that hyperplane. Indeed take any $z$ supported on $Y_A$ annihilating affine functions. Every nonconstant zero-sum tuple using one such vertex lies entirely in $A$, since it must be in one of the selected faces. Thus $Bz$ has degree at most three and its evaluations vanish outside $A$. The quartic $f_A Bz$ vanishes on all $T$, hence vanishes identically by the rank assumption. Therefore $Bz$ is the zero polynomial.

Fix an affine origin $y_0$ on the supporting hyperplane. The cubic part of that polynomial is

$$
 \tfrac12\sum_{y\in Y_A} z_y\,\partial_{y-y_0}^2 G .
$$

Constant and linear moments vanish, so the translation and lower terms of $F$ do not contribute. Taking coefficients in the output variables shows that all coefficient quadratics of $v\mapsto\partial_v^2G$ on $H$ agree with affine functions on $Y_A$ in the translated coordinates. They span $r_H$ independent homogeneous quadratics by polarization and matrix transposition. Subtraction of the corresponding affine functions produces $r_H$ independent vanishing quadratics, proving the assertion.

Consequently the bounds on $|Y_A|$ for $r_H\ge1,2,3,4$ are respectively $30,26,23,21$, using the table when there are more than twenty vertices. With at most twenty there is nothing to check.

## A concise quintic lemma

For a concise quintic in five variables over a field of characteristic larger than five, $r_H\ge1$ for every hyperplane. If $r_H\le2$ then $r_K\ge4$ for every other hyperplane $K$. If $r_H=1$, $G$ is divisible by $L^3$ for $H=\ker L$.

To see this write $G=\sum_{j=0}^5 L^{5-j}g_j(u)$ in a linear coordinate system with four tangent variables $u$. The tangent quadratics obtained by all derivatives of order $j-2$ of $g_j$, $j\ge2$, span a space of dimension $r_H$. This follows by transposing the map taking second tangent derivatives of $G$, or by pairing each homogeneous piece with constant-coefficient differential operators of matching degree. Factorials up to five are invertible.

For $r_H\le2$ these quadratics for $j\ge3$ together involve at most two linear variables. They are the gradients of cubics obtained by differentiating the $g_j$ to degree three. If some such cubic has a gradient span of dimension two, it depends on only two linear variables, since the other directional derivatives vanish. Its gradients span the entire quadratic space in question. Otherwise each nonzero cubic is a multiple of a cube of one linear form. Squares of three pairwise nonproportional forms are independent, as seen by killing two of the forms separately with two directional derivatives and keeping the third. Thus at most two linear variables occur also in this case. These variable bounds pass from the derivatives back to the $g_j$ by differentiating in any omitted direction and testing all coefficients.

If two variables are needed for $j\ge3$, the corresponding quadratics already span dimension two, so $g_2$ depends only on them as well. The linear $g_1$ adds at most one variable, leaving an unused tangent direction in contradiction to conciseness. The same reasoning when $r_H=1$ excludes even one higher variable, and $r_H=0$ would give $G=L^4$ times a linear form, also impossible. Hence in the low-rank case

$$
 G=L^3 Q_2 + R(L,t)
$$

for a homogeneous quadratic $Q_2$ and a binary quintic $R$ with $t$ independent of $L$. If the higher terms vanish one may take $R=0$ and any such $t$. The restriction of $Q_2$ to $H$ is not a multiple of $t^2$, since otherwise the remaining $L^4$ times a linear form could not supply all four tangent variables.

For $K\ne H$ choose $y\in K$ with $L(y)=1$, replacing $t$ by $t-t(y)L$ so that $t(y)=0$. Consider $v\mapsto\partial_y\partial_v G$ on $K$. A kernel vector has $\partial_vG$ independent of the $y$ coordinate, hence equal to a multiple of $t^4$ by restriction to $L=0$. The kernel has dimension at most one by conciseness. For a nonzero kernel vector this multiple is nonzero. In coordinates along $y$ write

$$
G=\alpha t^5+\beta Lt^4+\chi L^2t^3+L^3q(u)+L^4\ell(u)+aL^5 .
$$

The $L^2$ coefficient of $\partial_vG$ gives $3L(v)q+3\chi t(v)t^2=0$. Since $q$ is not proportional to $t^2$ this implies $L(v)=0$. At $L=0$ the nonzero multiple of $t^4$ now forces $\alpha t(v)\ne0$. The same $L^2$ equation therefore gives $\chi=0$. The $Lt^3$ coefficient then gives $\beta=0$. Hence every $\partial_y\partial_wG$ vanishes on $H$, while $\partial_v^2G$ restricts to $20\alpha t(v)^2t^3\ne0$. This supplies a fourth independent second derivative when the kernel is nonzero. With zero kernel the four are immediate.

## Finishing the localization

By (3) some facet has at least 24 pure vertices, so its direction $H$ has $r_H\le2$. Every other direction contributes at most 21 pure vertices per facet by the quintic lemma. At most two distinct supporting facets are parallel in a fixed direction. If $H$ occurs only once we get at most $30+3\cdot21=93$, impossible.

If $H$ occurs twice and $r_H=2$, we get at most $2\cdot26+2\cdot21=94$, so all deficits vanish. Order the parallel pair first in (2). The second facet now has all 32 vertices outside the first, making the quadratic defect term zero instead of three. This contradicts equality in (3).

Finally suppose the parallel pair has $r_H=1$. Denote its deficits by $a',b''$ and the other two by $c'\le d'$. For any affine-annihilating $z$ on $O$, the cubic part of $Bz$ is divisible by $L$ since $G$ is divisible by $L^3$. Thus $Bz$ restricts to a quadratic on each of the parallel hyperplanes. The two restrictions contribute at most $(a'+b'')/2$ dimensions together by the table. Their common kernel is divisible by the two distinct affine equations, leaving an affine factor as before. Its dimension is at most one for $c'\le4$ and at most two for $5\le c'\le9$, hence at most $1+(c'+d')/2$. This yields

$$
 |O|\le 7+\Delta/2,\qquad |Y|\ge104 .
$$

But the pure count is at most $2\cdot30+2\cdot21=102$. This final contradiction proves case 2.

## Private sites and the lift

Let $S$ be the quotient of the 126-dimensional quartic evaluation space in dual coordinates by the rows of $X$, so $\dim S=3$. If the private classes in $Q$ span $S$, case 2 applies. Otherwise all dependencies modulo $X$ are generated by dependencies on at most three private sites, by eliminating against a basis of at most two. These use at most three carriers, so case 1 localizes each. Since the rows of $X$ are independent the resulting relations with coefficients on $X$ are unique. This proves case 3.

For completeness, fix a vertex $x$ and consider all private sites whose carrier omits $x$, without restricting the total number of carriers. Dependencies among their classes are generated by ones on at most four sites, by elimination against a basis of at most three. Each localizes away from $x$ by cases 1 and 3. For any initial linear section of $S$, the coefficient of the row at $x$ in the difference between the lifted class and the actual row of each such site therefore defines a linear functional on their span. Extend it to $S$ and subtract that functional times the row of $x$ from the section. Make these independent adjustments for every vertex. The resulting section lifts every private class to its actual row plus a combination of rows of vertices of its own carrier.

## A necessary rank drop for a 123-point candidate

Write $\sigma:S\to\operatorname{Sym}^4 V$ for the section above, where $\dim V=6$. For every selected private interior marker $q_i$ of a maximal marked face, let $s_i$ denote its nonzero class and $f_i$ a supporting form exposing that face, in homogenized coordinates. The class is nonzero by case 1 and interpolation on the single face together with $q_i$. Contraction gives $f_i\sigma(s_i)=0$ because the lifted terms are all on the face.

Suppose the $f_i$ span $V^*$. Then **some projective line through two distinct marker classes contains a set of indices whose deletion drops the rank of the normals**. This applies provided there are two distinct projective classes. If they were all the same, every normal would annihilate the same nonzero tensor, already impossible under the spanning assumption.

To see the rank drop, for independent $s_i,s_j$ let $W_{ij}=\langle s_i,s_j\rangle$. The linear map $s\mapsto f_if_j\sigma(s)$ vanishes on $W_{ij}$. Every $f_k$ with $s_k\notin W_{ij}$ annihilates its entire image, since the triple contraction vanishes on the basis $s_i,s_j,s_k$. If the normals outside this projective line span $V^*$, this forces $f_if_j\sigma=0$. If this happened for every pair, fix $i$. The normals with classes different from $[s_i]$ span $V^*$ because they include the complement of any such line through $[s_i]$. Thus $f_i\sigma=0$. Repeating for every $i$ forces $\sigma=0$, contradicting that it is a section.

This gives a necessary incidence test. For example, if no projective line contains more than two indexed markers and deleting any two normals preserves their full rank, such a family is impossible. Configurations with smaller normal span or with an exceptional line still need an argument.
