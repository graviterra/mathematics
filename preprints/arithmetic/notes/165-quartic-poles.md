# A parity argument removes the smooth quartic at the cofactor bound

Research derivation • 14 December 2026

Two branches are tight in the $1/6$ calculation of [note 157](157-small-line.md). They have degree three or four and order one along the modular line. Here we remove the **entire nonsingular quartic branch**, including tangencies. The reason is a parity property of two derivatives of a plane quartic. This narrows the obstruction to increasing the exponent. It is not an unconditional increase of the $1/6$ bound.

## 1. An odd degree on a quartic

Let $C$ be a smooth projective plane quartic over $\mathbb Q$. Write $f,T$ for independent linear forms and $W_1,W_2$ for a rational basis of the plane $f=0$ in the underlying three-dimensional vector space. On $C$ take
$$
                 k_i=\frac{\partial_{W_i}C}{f T^2},\qquad i=1,2.
$$
These are rational functions because numerator and denominator have equal degree. Put $L=\mathbb Q(C)$.

**Parity theorem.** The two functions are not both constant and
$$
            [L:\mathbb Q(k_1,k_2)]\quad\text{is odd}.              \tag{1}
$$
In particular the minimal polynomial of $f/T$ over $\mathbb Q(k_1,k_2)$ has odd degree.

Use the nonsingular projective model of the image curve. We use the standard [correspondence between curves and function fields](https://stacks.math.columbia.edu/tag/0BXX) and the [degree formula for extensions of discrete valuation rings](https://stacks.math.columbia.edu/tag/0EXQ). Over algebraically closed constants the ramification indices above any one point sum to the degree. One way to see this is to take the integral closure of the local discrete valuation ring in the finite extension. It is a finite torsion-free module of rank the degree. Reduction by a uniformizer has that length and decomposes into local pieces of lengths equal to the ramification indices. The constant extension does not change the degree here. The curves are geometrically integral, and the rank on a dense open set is unchanged under scalar extension.

Change coordinates over the rationals so $f=Z$ and the two derivatives are $C_X,C_Y$. Work over the algebraic closure. For a point $R$ write the pole size as the maximum pole order of the two functions, with zero in the absence of a pole. Where this size is positive the limiting direction $[k_1:k_2]$ is well defined, by canceling the common power of a local parameter.

* At any point $R$ on $Z=0$, let $a=\operatorname{ord}_R Z$ and $s=\operatorname{ord}_R T$, using local linear forms divided by a nonvanishing coordinate. The common vanishing order of $C_X,C_Y$, meaning the lesser of the two, is exactly $a-1$. In the chart $X=1$ write the local coordinates as $u=Y/X,v=Z/X$. If $a=1$ then $C_Y$ is nonzero. For $a>1$, smoothness gives $C_Z\ne0$ and $u-u(R)$ is a local parameter. Differentiating $C(1,u,v(u))=0$ shows that $C_Y$ has order $a-1$. Characteristic zero is used here. Euler's identity on the curve gives $C_X=-uC_Y-v C_Z$. The common order follows, and the direction is $[-u(R):1]$. Interchange $X,Y$ for the other chart. Thus the pole size is $1+2s$, always odd, and different points on $Z=0$ have different directions.
* At a point on $T=0$ off $Z=0$, Euler's identity and smoothness exclude $C_X=C_Y=0$. Thus the pole size is $2\operatorname{ord}_R T$, always even. No other points are poles.

The first line meets the quartic, so a pole exists. Choose one of these odd poles $R$ and its image point $Q$ on the nonsingular model of the image. All points above $Q$ have the same limiting direction. Only $R$ among them can lie on $Z=0$. The sum of the pole sizes above $Q$ is therefore odd. Each size is the pole size downstairs times its ramification index. The sum is the pole size downstairs times the field degree, proving (1). This argument permits $T=0$ to pass through the chosen point, a multiple intersection with $Z=0$, and singularities of the plane image. The source quartic is assumed smooth.

## 2. From this field calculation to a split

Take $N=pq$ with distinct equal-width odd primes. Use a two-dimensional slice of [note 150](150-cofactor-boxes.md), where $P=(u,v,1)$ is the unknown integral point and $f(P)=y$ is the actual prime cofactor, with $y\mid N$. Set $T$ equal to the last coordinate. Keep the original integral $f$ throughout. Its content either gives a split or is one, because it divides $y$. Constant forms are checked directly.

Let $D_H=\operatorname{diag}(H_1,H_2,1)$, $Z_0=H_1H_2$, and $B=\|C(D_H X)\|_\infty$ for a primitive irreducible auxiliary curve through $P$. Write $I=(N,f)$ and suppose the curve has order one in $I$. Use the exact integer kernel basis $W_i$ and lengths $L_i=\|D_H^{-1}W_i\|_2$ of note 157, ordered by length. We have
$$
                 L_1L_2\ll\sqrt N/Z_0.
$$
Every $\partial_{W_i}C$ belongs to $I$ since $f(W_i)=0$. At $P$ it follows that
$$
       k_i(P)=\partial_{W_i}C(P)/y \in\mathbb Z,\qquad
       |k_i(P)|\ll B L_i/\sqrt N .                               \tag{2}
$$
If the first derivative vanishes at $P$, intersection with $C$ recovers the point. The derivative is nonzero as a polynomial by absolute irreducibility, as in note 157. Thus on a surviving branch $L_1\gg\sqrt N/B$.

Assume
$$
    N^{1/6}\le Z_0\le N^{1/6+\delta},\qquad
    B\le N^{1/3+5\delta},\qquad \deg C=4.
$$
Then $L_2\ll B/Z_0\le N^{1/6+5\delta}$ up to a constant. Both integers in (2) have size $O(N^{10\delta})$. When $C$ is smooth the minimal equation of $f/T$ over their function field has odd degree by (1). The two integers lie on its auxiliary image curve. Apply [note 164](164-odd-degree.md) to this equation. Choosing $\delta>0$ sufficiently small gives a proper split. The bound for $\delta$ can be chosen uniformly since all relevant degrees are bounded independently of $N$.

Here are details of obtaining the equation. Choose a nonconstant $k_i$, call it $u_0$, and use an indeterminate $s$ for it. On $T=1$ impose $C=0$ and $\partial_{W_i} C-s f=0$, inverting $f$ by one additional equation $h f=1$. Over $\mathbb Q(s)$ this is the function field of the source, finite over $\mathbb Q(s)$. Indeed the graph before localizing at nonzero polynomials in $s$ is an open part of the integral curve and $s$ is transcendental there. After localization the ring is a zero-dimensional domain of finite type over a field, hence a finite field extension. Compute a vector space basis by polynomial elimination. The first linear dependence of the powers of the other reading gives its minimal polynomial over $\mathbb Q(s)$, hence the image curve after clearing denominators and removing content. Over this intermediate field do the same with $f/T$. All equations have fixed numbers of variables and bounded degrees. Standard fixed-degree elimination and linear algebra use polynomial bit time, with all rational function degrees bounded by constants. Equivalently the first dependencies can be found by expanding in a basis of the graph algebra over $\mathbb Q(s)$. The image is geometrically integral because the source is.

Zeros of any nonzero denominator or leading coefficient on the source are handled by direct intersection. These are finite sets. In particular this handles a point where every coefficient of a cleared equation vanishes upon specialization. The procedure never needs the numerical values of the readings to build the equation. The same reduction works for a singular source whenever the computed minimal degree is odd, or when the two orders of the resulting equation in note 164 differ.

## 3. What happens at the cubic

For $\deg C=3$ use $B\le N^{3/8+4\delta}$, keeping the same size assumptions on $Z_0$. The restriction to the exact kernel plane has coefficients divisible by $N$, and is not zero, by [note 157, section 3](157-small-line.md). Thus
$$
 L_2\gg (N/B)^{1/3},\quad
 L_1\ll N^{1/8+4\delta/3},\quad L_2\ll N^{5/24+4\delta}.
$$
The second estimate uses the product bound and the third uses the nonzero derivative estimate. Every coefficient of $C(SW_1+VW_2)$ involving $S$ has size
$$
            \ll B L_1 L_2^2\ll N^{11/12+8\delta}.
$$
For $\delta<1/96$ and sufficiently large $N$ these coefficients vanish exactly. Thus the restriction is an integral multiple of $N V^3$. Differentiating shows that $f$ divides $\partial_{W_1}C$ over the rationals. Its primitivity gives
$$
                  \partial_{W_1}C=f R
$$
for an integral linear form $R$. Its value at the point has size $O(N^{16\delta/3})$ by (2), using the derivative quotient in the affine chart. If $R/T$ is nonconstant on the curve, compute the minimal equation of $f/T$ over $\mathbb Q(R/T)$ as above. It has degree at most three by intersecting with a line. Odd degree, or a degree-two equation with unequal orders, again suffices. If $R/T$ is constant, this particular reading provides no parameter.

## 4. How this changes the exponent calculation

For precision, choose a small positive $\delta\le1/10000$, further restricted by the fixed-degree small-coordinate bounds of note 164. This note gives a **conditional extension** of the cofactor search to $Z_0\le N^{1/6+\delta}$. The original result handles $Z_0\le N^{1/6}$ after a constant subdivision. At the larger exponent the following are the only branches still needed for this proof after the listed tests and intersections.

1. A cubic of order one with $B\le N^{3/8+4\delta}$ whose restriction is a pure cube as above, with a constant reading or an equal-order quadratic equation.
2. A singular quartic of order one with $B\le N^{1/3+5\delta}$ whose nonconstant readings give an even minimal degree with equal orders, or for which there is no nonconstant reading.

To verify the reduction, the first degree-ten determinant needs $62/66+(220/66)(1/6+\delta)<3/2$, which holds. The factoring and high-order derivative arguments in note 157 still apply with this strict margin. For the projected calculation use the notation of [note 155, section 5](155-growing-projection.md). At degree $e$ and modular order $t$ put $\theta=(e-2t)_+/(2(e-t))$ for $e>t$, zero otherwise, and $R_0=(e-2t)\theta-(e-t)\theta^2$. For a lower bound $B\gg Z_0^a N^c$ the asymptotic margin, up to a positive factor, is
$$
                        R_0+c-(e-a)(1/6+\delta).
$$
With the prior bounds in note 157 the only zero margins at $\delta=0$ are $(3,1),(4,1)$. At these two rows above the new height cutoffs use respectively $(a,c)=(0,3/8+4\delta)$ and $(0,1/3+5\delta)$. Both margins equal $\delta$. All other rows remain strictly positive. The [35 exact comparisons](quartic-margins.csv) include a finite projected-degree check at the probe value $1/10000$. For any smaller fixed positive $\delta$ one takes sufficiently large fixed projected degree divisible by 5040. Strict leading margins pay for all lower-degree terms and fixed LLL constants for sufficiently large inputs. Neither the probe value nor the finite degree in the table is claimed to suffice for the separate small-coordinate lemma.

In the original decision problem the product of the widths on every relevant rank-two slice is at most $2^{20}M$ with $M$ the number of cofactor candidates. For example $M\le N^{1/6+\delta/2}$ absorbs that fixed constant for sufficiently large inputs. The rank-three exclusion is unchanged since this exponent is below $1/4$. The claim is conditional on resolving or avoiding the two stated residual branches. No tests of smoothness or of an equation's degree require knowing the hidden point. A branch can be marked unresolved if its public data do not suffice. A verified factor still decides the query immediately.

The proof uses a genuine prime cofactor in (2). It does not automatically extend to a multiple of a divisor at an arbitrary modular line. The cubic and singular exceptions, and dense cases with many candidates, prevent a universal coverage claim. No formal proof assistant or historical priority is claimed.

## 5. A simple intersection suffices even on a singular quartic

There is a stronger local conclusion. Suppose the plane quartic is geometrically integral. If the restriction to $Z=0$ has a simple root $R$ off $T=0$, then
$$
                       [L:\mathbb Q(k_1,k_2)]=1.
$$
Thus the two readings determine $f/T$ rationally away from finitely many exceptional points. This removes every singular quartic with such a root from item 2 above. The root can be geometric. Testing the condition needs only squarefree decomposition of a binary quartic and removal of the possible root at $Z=T=0$.

Work on the normalization over algebraically closed constants. Write $D=C_X/C_Y$ in coordinates with $X(R)\ne0$. The denominator is nonzero at $R$ by simplicity. The function $D$ is nonconstant. A constant value would give a directional derivative vanishing on the whole quartic. Its degree is lower than four, so it would vanish identically and the quartic would be a binary form after a linear change.

In the chart $X=1$, on **any** branch over $Z=0$, Euler's formula and differentiation with respect to a uniformizer give
$$
                          D=-u+v u'/v'.
$$
Here $u=Y/X,v=Z/X$, and $v/v'$ vanishes to order one in characteristic zero. This identifies the limiting direction with the center on $Z=0$ even at a singularity. The other chart gives the reciprocal statement. At $R$ itself, $v$ is a parameter. The linear term of $-u+v\,du/dv$ cancels, so $D-D(R)$ has order at least two.

The pole size at $R$ is one. Thus the image point on the normalized image has pole size one, and the ramification index at $R$ is one. The function $D-D(R)$ downstairs has order at least two. Any further branch $Q$ over the same image point has pole size $e_Q$ and order of $D-D(R)$ at least $2e_Q$, where $e_Q$ is its ramification index. Its center cannot be on $Z=0$, since the direction singles out $R$ and $R$ is smooth. It must be on $T=0$.

In the chart $Z=1$ the tangent line of this branch passes through $R$ at infinity by the shared direction. Translate its center to the origin and make the tangent horizontal. Write $m=\operatorname{ord}_Q x$ and $j=\operatorname{ord}_Q y>m$ in these coordinates. The slope $dy/dx$ is a fractional linear change of $D$ taking its limiting value to zero. Its order is $j-m$. Consequently $j-m\ge 2e_Q$.

* At a smooth center the pole size is at least two, giving $j\ge5$.
* For a branch of multiplicity $m\ge2$, we get $j\ge4$.
* For $m=1$ at a singular center we get $j\ge3$, and at least one other branch at the center contributes at least one more intersection with that line.

In each case the tangent line, including its intersection at $R$, meets the quartic with total multiplicity at least five. This contradicts degree four. There is no further branch, so the degree is one. This proof explains the special role of a simple root. The first-order cancellation at that root forces excessive tangent contact at any proposed partner. In particular an outstanding singular case must have **no simple root off the second line**. The theorem does not say that all the remaining configurations occur arithmetically.

## 6. Geometric checks

The [ten exact examples](quartic-poles.csv) cover the five partitions of four for the line section, with two choices of $T$ per partition. All ten source curves passed the three affine smoothness tests. The total pole sizes ranged from 9 to 12. Four configurations had a pole of order three where the two lines met on the quartic. For each example the finite fiber over $(2,0)$ consists of one unramified point. This final check proves degree one for those examples, even for the section with a quadruple root. The general smooth proof in section 1 needs only odd degree. These examples use the two primes in their construction and test geometry only. See [the replay instructions](REPLAY.md) for the equations and independent fiber check.
