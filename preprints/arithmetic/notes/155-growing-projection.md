# Growing the degree after finding a fixed curve

Research derivation • 14 December 2026

There is a less expensive way to control a projection than estimating its least singular value. For the determinant it suffices to bound the successive distances between multiples of a polynomial. Ordering the monomials lets us do that with a loss depending only on the degree of the curve. The auxiliary degree can then grow with the bit length. This closes two equalities in the exponent calculation.

## 1. Statement

Let $N>1$ be odd, $b$ its bit length, $F$ any integral affine polynomial in two variables, $H_1,H_2$ positive integer radii and $Z=H_1H_2$. Suppose a point $P=(u,v)$ in the centered box has
$$
                       \sqrt{N/2}\le g=\gcd(N,F(P))<N .
$$
A proper divisor can be found in deterministic polynomial bit time when
$$
                  \boxed{\qquad (2^{18}Z)^{48}\le N^7 .\qquad}    \tag{1}
$$
The polynomial cost includes reading and reducing $F$. For each fixed nonnegative integer $K$, subdivision permits $Z\le b^K N^{7/48}$. The equal-radius exponent is $7/96$. The proof uses neither squarefreeness nor a hypothesis on the independence of reduced polynomials.

Under the promise of distinct odd primes of equal width, the original coefficient decision therefore has a polynomial algorithm when the count $M$ defined in [note 150](150-cofactor-boxes.md) satisfies
$$
                            M\le b^K N^{7/48}.                    \tag{2}
$$
This is a sufficient condition. A general bound of this size is false. The dense family in that note has $M\ge 2^w/32$ at common width $w$.

## 2. One fixed degree to start

Test both slopes by gcd, taking a proper split when available. Slopes zero modulo $N$ leave a constant or the [one-variable algorithm](08-two-intervals-and-small-roots.md), after multiplying a unit slope by its inverse modulo $N$. Otherwise normalize to $F=X+aY+c$ with $a$ a unit. Use $I=(N,F)$, $n_d=(d+1)(d+2)/2$, $w_d=dn_d/3$. The scaled lattice of polynomials of total degree through $d$ in $I^m$ has determinant
$$
           N^{A(d,m)} Z^{w_d},\qquad
           A(d,m)=m(m+1)(3d+4-m)/6,\quad 0\le m\le d .
$$
Indeed in integral coordinates $F,Y$ the coefficient of $F^iY^j$ must be divisible by $N^{\max(0,m-i)}$. The change is unimodular. Scaling the coefficients of $X^iY^j$ by $H_1^iH_2^j$ then gives the displayed determinant. Every evaluation at $P$ before scaling is divisible by $g^m$.

Use $d=7,m=2$, for which $n_d=36,A=23,w_d=84$. The first LLL row at parameter $3/4$ has scaled 1-norm at most
$$
       6\cdot 2^{35/4}N^{23/36}Z^{84/36}
                \le 6\cdot 2^{35/4-42}N^{47/48}<2^{-30}N.
$$
It vanishes at $P$ since $g^2\ge N/2$. Factor over the rationals and process every primitive integral factor $C$ in turn. On at least one branch $C(P)=0$. By the Mahler estimate of [note 152, section 4](152-curve-volume.md), the coefficient maximum $B$ of $C_H=C(H_1X,H_2Y)$ is at most $2^{14}$ times that first norm. The other scaled integral factors have Mahler measure at least one by successive leading coefficients. Thus $B<2^{-16}N$.

Treat a line by integral parametrization and the one-variable result as in note 152. For $e=\deg C\ge2$, compute its largest order $t$ in $I$ by the coefficient tests above. If $t\ge3$, a nonzero ordinary partial is in $I^2$ with value bounded by $7n_7B<N/2$. It vanishes at $P$, giving a coprime intersection. This leaves $0\le t\le2$. Homogenizing $F,C$ and each term of the coefficient expansion in $F,Y$ preserves membership in the homogeneous ideal power used in [note 154](154-line-derivative.md).

## 3. The exact kernel and a degree-independent volume estimate

For each remaining $C=\sum C_i(Y)F^i$, form its order-$t$ initial polynomial
$$
         \sum_{i=0}^t \big(C_i/N^{t-i}\bmod N\big) U^{t-i}V^i .
$$
Test each scalar coefficient by gcd against $N$. Unless this splits $N$, at least one is a unit by maximality of $t$. Multiplication by this initial polynomial over $(\mathbb Z/N)[Y,U,V]$ is injective. At a prime power where a proposed multiplier is nonzero, remove its common power of the prime and reduce modulo that prime. The product remains nonzero since both polynomials are then nonzero over a field. The initial polynomials multiply by coefficient convolution, so for $m\ge t$,
$$
                    C G\in I^m\quad\Longleftrightarrow\quad
                               G\in I^{m-t}.                      \tag{3}
$$
This extends [note 153, section 3](153-powered-curve.md) to order two, including instances where the unit is in a coefficient of $U^2$ or $UV$.

Take $d\ge e$, $t\le m\le d$, $m-t\le d-e$. Write
$$
 s=n_{d-e},\quad r=n_d-s,\quad
 J=A(d,m)-A(d-e,m-t),\qquad W=w_d-w_{d-e}.
$$
Project the scaled lattice orthogonally off the space of all scaled multiples of $C$. The result has rank $r$. By primitivity and (3), its kernel in the lattice is exactly the scaled multipliers in $I^{m-t}$ through degree $d-e$, followed by multiplication by $C_H$.

**Volume lemma.** Multiplication by $C_H$ on the ordinary coefficient space through degree $d-e$ expands $s$-dimensional volume by at least
$$
                         M(C_H)^s\ge (2^{-2e} B)^s,               \tag{4}
$$
where $M$ in this formula denotes Mahler measure. To see this, order the input monomials by increasing lexicographic order, first comparing the exponent of $X$. For each monomial $L$ and any real combination $G$ of earlier monomials, $L-G$ has leading coefficient one in lexicographic order. On the two unit circles the one-variable Mahler lower bound on the leading coefficient, first in $X$ and then in $Y$, gives $M(L-G)\ge1$. Therefore
$$
                  \|C_H(L-G)\|_2\ge M(C_H)M(L-G)\ge M(C_H).
$$
Taking the infimum over $G$ bounds the corresponding Gram–Schmidt distance. Multiplying the distances proves (4). This argument works in any fixed number of variables and for any finite monomial set. It permits small individual singular values.

The projected determinant is the original determinant divided by the kernel covolume, by extending the saturated kernel to a lattice basis. Thus
$$
                   \det\pi L_{d,m}\le 2^{2es}N^J Z^W B^{-s}.      \tag{5}
$$
The previous elementary estimate cost $2^{2ds}$ instead. That would grow too fast for the endpoint argument below.

A nonzero projected row has an exact integral preimage in the original lattice. Evaluation at $P$ pairs the projection with the normalized monomial vector, since that vector annihilates every scaled multiple of $C$. The preimage vanishes at $P$ and is coprime to $C$ whenever the projected LLL bound satisfies
$$
             \sqrt{n_d}\,2^{(r-1)/4}(\det\pi L_{d,m})^{1/r}<g^m . \tag{6}
$$
Solve the isolated intersections and verify the gcds. In particular no second ordinary LLL row is assumed independent.

## 4. Estimates to insert

Use the following table on any branch where the preceding tests and the indicated additional intersections have not already given a split. In each row we use
$$
                   g^{mr} B^s\ge
                   2^{-mr/2-15s}N^{mr/2+c_0s}Z^{a_0s}.            \tag{7}
$$

| $t$ | $e$ and case | $a_0$ | $c_0$ | Justification |
|---:|---|---:|---:|---|
| 0 | all | 0 | 0 | integrality |
| 1 | 2 | $2/3$ | $1/3$ | conic determinant |
| 1 | 3 smooth | 1 | $1/6$ | square divisibility of cubic determinant |
| 1 | 3 singular with $\nu\ge1$ | $6/5$ | $1/5$ | binary resultant |
| 1 | 3 singular with $\nu<1$ | 0 | $1/2$ | combined estimate below |
| 1 | 4 through 7 | 0 | $1/4$ | matrix derivative |
| 2 | 2 | 0 | $2/3$ | constant derivative |
| 2 | 3 through 7 | 0 | $3/4$ | matrix derivative |

For conics and cubics at order one use [note 152, sections 5 and 6](152-curve-volume.md) and [note 153, section 5](153-powered-curve.md). Solve rational singularities explicitly. For a geometrically irreducible singular cubic $\nu$ denotes the scaled Euclidean length of its primitive singular vector. When $\nu<1$, the singularity at infinity gives a split, a one-variable problem of radius at most $2Z$, or $Bg\ge2^{-11}N$. In the last case use $g^{mr} B^s\ge 2^{-11s}N^s g^{mr-s}$ with $mr\ge s$ below. No lower bound $B\gg\sqrt N$ on its own is assumed for that case.

The derivative estimates are [note 154, (1) and (2)](154-line-derivative.md) with $g\ge\sqrt{N/2}$ and $Z\ge1$. The constant in (7) covers them since $32 e n_e\le8064$ for $e\le7$. All the extra intersections are attempted without testing the hidden gcd bound.

## 5. Choosing degrees and proving the endpoint

For each row put
$$
 \theta=\frac{\max(0,e-2t)}{2(e-t)}
 \quad(e>t),\qquad \theta=0\quad(e=t).
$$
Use $d=120\lceil b/120\rceil$ and $m=\theta d$ for positive $\theta$, otherwise $m=t$. All denominators divide 120. These choices have $0\le m-t\le d-e$. Define
$$
 \begin{aligned}
 V&=W-a_0s,\qquad R=(e-2t)\theta-(e-t)\theta^2,\\
 T&=mr/2-J+c_0s-(7/48)V,\\
 P_*&=(15+2e)s+r\big(d/16+(r-1)/4+m/2\big).
 \end{aligned}
$$
Here $P_*$ is a cost, unrelated to the point. Each expression $V,T,P_*$ is a polynomial of degree at most two in $d$. The coefficient of $d^2$ in $T$ is
$$
                     \tfrac12\big(R+c_0-(7/48)(e-a_0)\big).
$$
Indeed $r=ed+O(1)$, $s=d^2/2+O(d)$, $W=e d^2/2+O(d)$ and $J=(2t\theta+(e-t)\theta^2)d^2/2+O(d)$. Maximizing $R$ over nonnegative $\theta$ gives the choice above. The [twenty rational comparisons](line-budgets.csv) give nonnegative leading coefficients. Equality occurs for the smooth cubic and the order-one quartic. Their exact $T$ are $1/6-d/4$ and $1/6-5d/24$ respectively. Leading terms alone would miss both deficits.

Here is a finite check covering the entire unbounded range of $d$. Write $T=T_0+T_1d+T_2d^2$. In all twenty cases $V$ and
$$
                   18V-P_*+\min(0,T_0)d+\min(0,T_1)d^2            \tag{8}
$$
have strictly positive coefficients in $d-120$. So does $mr-s$ in the singular row where it is needed. The [coefficient table](line-padding.csv) gives $T_i$ and the first positive integer replacing 18 for which the latter cost comparison has this property. The maximum listed is 17. To check directly, for each polynomial $A+Bd+Cd^2$ test $A+120B+14400C$, $B+240C$, $C$ for positivity. All entries are rational and the [replay instructions](REPLAY.md) give a direct calculation by monomial sums.

For $d\ge120$ we have $\log_2\sqrt{n_d}\le\log_2 d\le d/16$. By (5) and (7) the strict inequality
$$
                  P_*+V\log_2 Z < (mr/2-J+c_0s)\log_2 N
$$
suffices for (6). Under (1) this follows from $18V-P_*+T\log_2 N>0$. In fact $0<\log_2 N\le b\le d$ and $T_2\ge0$, so (8) is a lower bound. This proves (6), including the two equalities.

## 6. Complexity and the coefficient decision

The degree of the initial factorization is seven. The second lattice has $O(b^2)$ ambient coordinates and projected rank $O(b)$. Its generator entries have polynomial bit size by the coefficient formulas. Orthogonal projection uses a rational Gram inverse of polynomial bit size by determinant bounds. Clear a common denominator, compute an integer basis and retain preimages, or solve for an exact preimage after reduction using [polynomial-time integer normal forms with transformations](https://epubs.siam.org/doi/10.1137/0208040). Restore the scale for the norm test. LLL and integral lifting have polynomial bit complexity. Resultants have polynomial degrees and coefficient bit lengths by Sylvester determinants. Check all integer roots by rational factorization and substitution, including degree drops. Coprimality excludes an entire common vertical line. The large dimensions can make this procedure expensive in practice.

For $Z\le b^K N^{7/48}$ partition the longer coordinate into consecutive blocks of radius at most $\lfloor H_{\max}/(2^{18}b^K)\rfloor$, translating the constant in $F$. If this radius is zero the longer coordinate has only polynomially many possibilities and each leaves a univariate problem. Otherwise the block count is $O(2^{18}b^K)$ and each product of radii satisfies (1). A singleton can also be handled directly as a univariate problem.

For (2) repeat [note 150, sections 2–5](150-cofactor-boxes.md) with the new count and slice threshold, comparing by forty-eighth powers. The three-direction exclusion continues to apply since $7/48<1/4$. The product of the two radii of a retained slice is at most $2^{20}M$ and the extra constant is absorbed in the subdivision. With no unresolved slices and no split the answer is yes. A true missed prime would force a split. All other definite answers are verified from a proper divisor.

## 7. Checks and scope

In [195 exact Gram determinant checks](line-volume.csv) the volume bound (4) always held. For 180 varied polynomials even the stronger inequality with $B$ replacing $2^{-2e}B$ happened to hold. It failed in 11 of 15 controls using $(1+X)^e$. For example at $e=10,d=17$ and $s=36$ the squared volume divided by $B^{2s}$ had base-two logarithm between $-89$ and $-88$. The examples show why the coefficient loss in (4) cannot simply be dropped.

The [eight constructed affine systems](line-seventh.csv) satisfy $Z^{48}\le N^7$ and fail $Z^{70}\le N^9$. These are comparisons of the bare exponents, with no factor $2^{18}$ in the trial radii. The first two degree-seven rows of order two already had norm below $N/2$ and were coprime on all eight. All eight recovered the designated divisor by exact intersection and gcd. The largest input had 1,280 bits. This tests a shortcut, leaving the growing projected lattice unbenchmarked. [Note 154](154-line-derivative.md) tests its separate derivative step.

In the [census of equal widths 4 through 11](line-screen.csv), 5,344 more mixed queries have $M^{70}>N^9$ and $M^{48}\le N^7$. There were 4,363 yes and 981 no, all matching independent prime-base carries. In 1,502 of the added queries the surviving span exceeded $N^{1/4}$. Altogether 23,416 of 1,803,910 mixed queries met the new bare threshold. This census enumerates the small sets to measure the size conditions. It gives neither the runtime of the covering algorithm nor coverage exclusive of other procedures.

This is a research derivation without formal verification or a claim of priority. The coefficient problem for general inputs remains open.
