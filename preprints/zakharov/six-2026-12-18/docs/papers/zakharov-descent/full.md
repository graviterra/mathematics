# A projected site cannot lie inside the hull of other full sites

[Descent](README.md) · [Construction and planar moment arguments](replacement.md) · [The planar sum theorem](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/reflections-2026-12-16/plane/README.md#two-directions-with-arbitrary-shapes)

**Theorem.** In an admissible algebraic array with a rational projection and two free coordinates, call a projected site *full* if it carries four labels. If a site $q$ is in the convex hull of full sites other than itself, it cannot carry even one label. This holds for every denominator and in every projection dimension. No localization hypothesis is needed.

This is a written argument. It uses the planar sum theorem from the linked repository and the block and moment arguments in [the preceding note](replacement.md). The split-prime character-sum lemma there is an independent route for small denominators and is not needed here.

## Select a comparison

Choose an affinely independent family of full sites $v_i$ and write
$$
q=\sum_i \frac{b_i}{m}v_i,\qquad b_i\in\mathbb Z_{>0},\qquad \sum_i b_i=m.
$$
Such a representation exists by minimizing the number of sites, then using rational linear algebra. Keep four labels at each $v_i$ and one label at $q$, whose free coordinates are $y_q$. This support is active by mixing the displayed mean with the label at $q$. Its deficiency is at most one. Deficiency one is excluded by [the interval proof of (2)](replacement.md#two-applications-of-the-interval-argument), since there are no triple corners. That proof uses only the selected sites and the displayed representation.

In deficiency zero choose rational coordinates on this support by a common invertible change in the two free rows and addition of projected rows. This is possible because four labels at a site span the height plane, and all rows on the support have a rational basis. Let $A_i$ be the four heights at $v_i$. Each is a hollow quadrilateral and has two parallel opposite sides by [the diagonal argument](replacement.md#which-shapes-need-this-test).

At arbitrarily large good primes $p\equiv1\pmod{2m}$ take
$$
k_i=(p-1)b_i/m
$$
copies of $A_i$. Their sumset must miss $u=-y_q$ in the plane. Otherwise these choices and one copy of the center label give a nonconstant zero sum of length $p$, impossible by [reduction](replacement.md#reduction-and-the-two-label-case). We can insist on these primes by including roots of unity of order $2m$ in the splitting field. We can also impose any finite exclusions for denominators and distinct points.

## When all shapes are parallelograms

Let $o_i$ be the center of $A_i$. The sumset is invariant under reflection about $\sum_i k_i o_i$. The planar sum theorem gives at most one missing target. That target must be fixed by the reflection, so
$$
-y_q=\sum_i k_i o_i=-\sum_i (b_i/m)o_i\pmod p.
$$
This holds at arbitrarily large primes and hence over the rationals. But $o_i$ is the mean of the four heights. Thus the label at $q$ is a convex combination of the other labels with strictly positive coefficients. Mixing in the label itself contradicts admissibility.

## The remaining trapezoid

The [block argument](replacement.md#an-arbitrary-denominator-test-using-a-block-of-choices) reduces the other possibility to at least one trapezoid of ratio two. Use the subsequent moment argument there. We recall its conclusions in the notation needed here.

* After translations of individual slots, with corresponding adjustment of $u$, the trapezoids have shape $(0,\pm1),(1,\pm2)$ in the same coordinates, and the parallelograms are centered at zero. We can assume there are at least four distinct projective roots of the product of the quadratic leading forms. With at most three roots, sending a root to infinity gives the nonzero binomial coefficient in the preceding note.
* In the chart $(X,Y)=(z,1)$ the trapezoid's quadratic is $z$ up to a nonzero scalar. Each parallelogram's quadratic is the product of its two side forms up to scale. Those forms are among $Y,X-Y,X+Y$ up to scale. The dehomogenized product is thus, up to scale,
$$
P=z^a(z-1)^b(z+1)^c.
$$
Here $a$ is the total number of trapezoid slots. Each finite root has multiplicity less than $p$, and $D=\deg P\ge p-1$ since each quadratic has at least one finite root.
* Write $Q_i,T_i$ for the quadratic and cubic moments with the same affine-dependence weights at an individual slot. Put $R=\sum_{\rm slots} T_i/Q_i-u\cdot(z,1)$ in this chart. If $u$ is missing, the identities we use are
$$
[z^{p-1}]P=0,\qquad PR=-\frac{z^2-1}{2}P'. \tag{1}
$$

### Removing one vertical side form

Suppose some parallelogram has side forms $Y$ and $L$, up to scale. Center it at zero. On this one slot use **antisymmetric** weights at opposite points, chosen to have leading form $L$ in degree one. Such weights exist since the two opposite pairs supply independent vectors. Their total mass and second moment vanish. For the original affine-dependence weights on this centered parallelogram, the cubic moment also vanishes by symmetry.

The new total order is $2p-3$. For $p>3$ only the top product in the indicator of the target contributes. To attain total degree $2p-2$ we must take either the next moment in one slot or the linear term of the shift by $-u$. The altered slot has zero next moment. The leading product has changed by a nonzero scalar times $1/Y$, since the old form was proportional to $YL$. In the chart $Y=1$ this gives exactly
$$
[z^{p-1}]PR=0.
$$
Equivalently, expand the product of the slot exponential series times the series for the shift, retaining only bidegrees at most $(p-1,p-1)$. All needed factorials are invertible. At total degree $2p-2$ exactly one degree beyond the product of the leading terms is available.

The coefficient of $z^{p-1}$ in any derivative vanishes in characteristic $p$. Apply this to $((z^2-1)P/2)'$ and use (1). It gives
$$
[z^{p-2}]P=[z^{p-1}]zP=0.
$$
Two adjacent zero coefficients here are impossible. Indeed write $P=z^p A+B$ with $\deg B\le p-3$. The logarithmic derivative gives
$$
z(z^2-1)P'=\big(Dz^2+(b-c)z-a\big)P .
$$
The terms involving $B$ have degree at most $p-1$, and the terms involving $A$ are divisible by $z^p$. Consequently $A$ and $B$ satisfy the same equation separately. At each root $r$ of $P$ a nonzero polynomial solution must have multiplicity congruent to the multiplicity of $P$ modulo $p$, by comparing residues of the logarithmic derivatives at $r$. Since these multiplicities of $P$ are below $p$, every nonzero solution is divisible by $P$. Both $A$ and $B$ have smaller degree than $P$, a contradiction.

### No vertical side form

Every parallelogram now has side forms $X-Y$ and $X+Y$. Thus $b=c$, $a+b=p-1$, and
$$
[z^{p-1}]P=[z^b](z^2-1)^b=(-1)^{b/2}\binom b{b/2}\ne0\pmod p .
$$
Indeed $b$ is even because every $k_i$ is even, and $0\le b<p$. This contradicts (1), finishing the proof. $\square$

## Why the choice of primes matters

There is a sharp obstruction to dropping the parity condition from the last coefficient calculation. Let $p$ be odd, let $a+b=p-1$ with $a,b$ odd, and use $a$ copies of $A$ and $b$ copies of $B$, where
$$
A=\{(0,\pm1),(1,\pm2)\},\qquad B=\{(0,0),(1,\pm1),(2,0)\}.
$$
Then $(a+2b,0)$ is missing modulo $p$. Indeed both integer totals $x+y,x-y$ have parity $a$, and each lies between $-a$ and $3a+2b$. Relative to $a+2b$ the deviations are strictly between $-2p$ and $2p$. If they are divisible by $p$ they vanish by parity. Thus $x=a+2b$ and $y=0$ as integers. Maximizing $x$ forces each copy of $A$ to use $(1,\pm2)$ and each copy of $B$ to use $(2,0)$. The odd number of signs prevents $y=0$.

As a finite check, take the same $A$ and the three parallelograms $\{0,u,v,u+v\}$ obtained from pairs of directions in $\{(0,1),(1,1),(1,-1)\}$. For every prime from 5 through 37, enumerate all count vectors on these four shapes with positive first count and sum $p-1$. Start with $\{(0,0)\}$ and successively add one shape at a time modulo $p$. All 3,056 count vectors with even entries covered the plane. The misses in this test were exactly the odd cases just exhibited. This check samples fixed shapes and does not enter the proof.

## Effect on replacement

In the localized setting of [the common height construction](replacement.md), with centers of population at most two and corners of population at most four, the all-full obstruction disappears for **every** denominator. If the construction fails, a center with two labels must have precisely one triple corner of weight one, all other corners full, and deficiency zero. A corner of size one or two already provides capacity two, and total triple weight at least two does as well.

The [signed height lattice](exceptional.md) and [balanced normals](balance.md) exclude that remaining pattern. The following separate nine-label argument gives a shorter obstruction in the segment case.

### Centers on segments and a test for larger faces

The exceptional center must have **at least two full corners**, so $m\ge3$. Indeed, with just one full corner the whole restriction has affine dimension at most three and nine labels. Normalize the three projected levels to $0,1,m$, with populations $4,2,3$ in that order, since the triple corner has weight one. By [Kryeziu, Lemma 4.1](https://arxiv.org/pdf/2612.26343#page=14) every integral affine reading on nine admissible labels in dimension at most three has total divisible by three. This follows by summing the three pair identities in the prism description. Here the total would be $2+3m$. This is impossible. In particular the construction always works under the localization and population assumptions when every specified center is on a two-corner segment.

One can still test a larger face against the nine-label obstruction, with care about the signed coefficients. Use common rational coordinates on the deficiency-zero restriction. Let $A_i$ be its corner height sets including the triple, and let $y_0,y_1$ be the two center heights. Define
$$
M=\frac1m\sum_i b_i\operatorname{conv} A_i.
$$
The sum is a Minkowski sum. For a nonempty subset $C\subseteq\{0,1\}$ let $G_C$ be the additive subgroup of $\mathbb Q^2$ generated by

* all differences of two heights at any one corner,
* $y_c-y_{c'}$ for $c,c'\in C$,
* $\sum_i b_i a_i-m y_c$, with $a_i\in A_i$ and $c\in C$.

Above $q$, using all corners and these center labels, the signed heights are exactly $y_c+G_C$. Indeed the signed corner totals are the $b_i$ times a common integer, and each generator is realized by a signed change preserving both the mass and the projected mean.

**Test.** There cannot exist a rational hollow quadruple $U$ and a rational noncollinear triple $V$ in the height plane such that for every $u\in U,v\in V$
$$
(u+v)/2\in\operatorname{int}M,\qquad
u+v-2y_c\in G_{\{c\}}\quad(c=0,1).
$$

To prove this, make three artificial levels $0,1,2$ carrying $U,\{y_0,y_1\},V$. The same congruence forces a forbidden comparison, necessarily using all three levels. Its mean level is one, so the positive masses on the two extremes are equal, as are the signed totals there. Let $C$ denote the used center labels. The conditional positive height from the extremes is a convex combination of the pair means in the test, hence lies in $\operatorname{int}M$. It can be represented using **every** label at every original corner with the prescribed corner proportions. Indeed mix a small amount of the all-positive uniform choice into a representation of a nearby point of $M$. This gives the required positive comparison over $q$ with the original used center labels.

The signed height of the artificial comparison lies in $y_c+G_C$ for any $c\in C$. To see this, subtract the reference $y_c$ and pair the two signed lists of extreme coefficients into an integer matrix with the prescribed row and column sums. This is possible because their totals agree, by filling the last row and column after setting the other entries to zero. The displayed group tests now suffice term by term. Thus the comparison lifts, contradicting admissibility.

The test does not show that such $U,V$ always exist. Simply replacing all full corners by one averaged corner at level zero, keeping levels $1,m$ for the center and triple, would be unsafe. When $m>2$ the new signed mean may have a level strictly between $1$ and $m$, with no signed lift to the original simplex.
