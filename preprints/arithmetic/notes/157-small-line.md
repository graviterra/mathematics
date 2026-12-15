# Keeping the cofactor line gives the one-sixth exponent

Research derivation • 14 December 2026

**The part of the input that matters here is lost if we keep only residues.** The original cofactor is an integer linear form whose size throughout its box is at most a constant times $\sqrt N$. The plane on which that particular integer form vanishes has a two-dimensional lattice. Its short direction lets us differentiate a curve while keeping every modular power. The second direction tests whether the curve could contain that entire plane. Together these settle the smooth cubic left in [note 156](156-rational-slope.md) for the forms that arise in the cofactor construction.

## 1. Result

Let $N>1$ be odd with bit length $b$. For $D=\operatorname{diag}(H_1,H_2,1)$ and $Z=H_1H_2$, let $f$ be a nonzero integral row of length three. Assume
$$
                      \|fD\|_1\le 2^8\sqrt N .                    \tag{1}
$$
Suppose for some $P=(u,v,1)^\top$ with $|u|\le H_1$, $|v|\le H_2$ we have
$$
                      \sqrt{N/2}\le g=\gcd(N,fP)<N .
$$
A deterministic polynomial-time procedure returns a proper divisor if
$$
                         \boxed{(2^{32} Z)^6\le N.}                \tag{2}
$$
For every fixed nonnegative integer $K$, $Z\le b^K N^{1/6}$ suffices by subdivision. The result also applies if a small row is given whose reductions differ from the original form by a unit multiplier modulo $N$. A guarantee of finding such a row for an arbitrary modular line is outside the theorem.

For the original coefficient decision under the promise of two distinct odd primes of common width, the construction in [note 150](150-cofactor-boxes.md) always gives (1) where it needs a bivariate split. Consequently the decision is possible in deterministic polynomial bit time whenever the count $M$ in that note satisfies
$$
                           \boxed{M\le b^K N^{1/6}.}               \tag{3}
$$
The algorithm receives $N,i,j$ and the width promise, without a count oracle. This increases the sufficient exponent from $7/48$ to $1/6$. The conclusion still depends on sparsity.

## 2. The exact plane

Use the reductions of [note 155](155-growing-projection.md) for slopes, including handling constant and univariate cases. Keep $f$ separately when normalizing the line to $F=X+aY+cT$ modulo $N$. The two ideals generated with $N$ coincide over the integers. Indeed the normalized row is a unit multiple modulo $N$ and the inverse unit recovers the original row modulo $N$.

Let a primitive irreducible rational curve $C$ of degree $e\ge2$ contain $P$, and use its homogeneous form. Put $B=\|C(DX)\|_\infty$ and suppose $C\in I^t$ where $I=(N,F)$, $1\le t\le3$. As in [note 154](154-line-derivative.md), try the singular intersections first. On an unsuccessful branch containing $P$ we may assume absolute irreducibility.

Use the rank-two lattice
$$
                  \Lambda=\{D^{-1}W: W\in\mathbb Z^3,\ fW=0\}.
$$
If $f_0$ is the primitive row in the same direction, its integer kernel has a basis whose cross product is $\pm f_0^\top$. Indeed append an integral vector pairing to one with $f_0$. This gives a unimodular basis. Applying $D^{-1}$ transforms the cross product by $D/Z$, so
$$
                  \det\Lambda=\|f_0D\|_2/Z\le 2^8\sqrt N/Z .
$$
Find an integral kernel basis by the extended Euclidean algorithm. Reduce in the scaled metric and order its two members by length $L_1\le L_2$, writing them as $D^{-1}W_1,D^{-1}W_2$. In dimension two, parameter-$3/4$ LLL gives
$$
                         L_1 L_2\le 2^9\sqrt N/Z.                 \tag{4}
$$
In fact the size-reduced coefficient has magnitude at most $1/2$ and the second squared orthogonal length is at least half the first, giving a product at most $\sqrt{3/2}$ times the covolume. All computations so far are public.

## 3. Two tests in opposite directions

The derivative in the constant direction $W_1$ preserves $I^t$, since it kills the original form $fX$ exactly. Its value at $P$ is divisible by $g^t$ and has magnitude at most $e n_e B L_1$, with $n_e=(e+1)(e+2)/2$. It is a nonzero polynomial of lower degree, since a ternary form independent of one direction would be geometrically reducible. Try the intersection. If no split results on the branch of the point then
$$
                        g^t\le e n_e B L_1 .                      \tag{5}
$$
Since $L_1^2\le L_1 L_2$, this already gives
$$
             B\ge 2^{-32} N^{t/2-1/4} Z^{1/2}
                       \qquad (2\le e\le10).                     \tag{6}
$$
Here $e n_e\le660$ and $g^t\ge 2^{-3/2}N^{t/2}$.

For the second test, restrict the entire polynomial to the plane by forming
$$
                            C(SW_1+TW_2).
$$
Every coefficient is divisible by $N^t$ since $f$ vanishes there. The restriction cannot be the zero polynomial over the rationals, since then the linear equation of the plane would divide $C$. Thus
$$
                     N^t\le 2^e n_e B L_2^e .                     \tag{7}
$$
Indeed each scaled monomial contributes at most $2^e B L_2^e$ to the coefficient 1-norm. Equations (4) and (5) give
$$
                     L_2\le 2^{20} B N^{(1-t)/2}/Z .
$$
Combining with (7) yields the second estimate
$$
          B\ge 2^{-32}
          N^{\,t/2-(e-t)/(2(e+1))} Z^{\,e/(e+1)}
                       \qquad (2\le e\le10).                     \tag{8}
$$
The constants follow from $2^9\cdot660\cdot2^{3/2}<2^{20}$ and $2^e n_e\,2^{20e}<2^{32(e+1)}$.

**The cubic gain.** At $e=3,t=1$ the bound is $B\ge 2^{-32}N^{1/4}Z^{3/4}$. The discriminant alone gave a constant times $N^{1/6} Z$. At $Z=N^{1/6}$ the new exponents add to $3/8$, precisely the power needed in the projected calculation. This works for both smooth and singular cubics. Neither their discrimination nor a separate analysis at infinity is needed. The literal integer equality defining the plane is crucial. A kernel modulo $N$ has a different dimension and covolume.

## 4. Completing the algorithm

Here are the parameters so that the proof can be checked independently of the general-line estimates.

1. Start with $d=10,m=3$ in the lattice of [note 155, section 2](155-growing-projection.md). The initial estimate of [note 156, section 3](156-rational-slope.md) holds with room to spare under (2). Hence $C(P)=0$ for some primitive irreducible factor of the first row. Try every factor. Lines are one-variable problems. Orders $t\ge4$ give an ordinary first derivative vanishing at $P$. The remaining orders satisfy $0\le t\le\min(3,e)$.
2. At each remaining order check the scalar coefficients of the initial form by gcd and use the kernel equivalence (3) of note 155. Its proof applies to order three without a change. Try the singular and directional intersections for positive orders. On an unresolved branch with the point, (6) and (8) hold.
3. For the projected search choose $d=5040\lceil b/5040\rceil$. Use $\theta=\max(0,e-2t)/(2(e-t))$ if $e>t$ and zero otherwise. Put $m=\theta d$ for positive $\theta$, otherwise $m=t$. The denominators divide 5040. The lattice can be very large. These are proof parameters.

Use the exact volume bound (5) of note 155 and write $s,r,J,W$ as there. To avoid ambiguity, set
$$
 \begin{aligned}
  (a_0,c_0)&=(0,0) &&(t=0),\\
           &=(e/(e+1),\, t/2-(e-t)/(2(e+1))) &&(e=2,3,\ t>0),\\
           &=(1/2,\, t/2-1/4) &&(4\le e\le10,\ t>0).
 \end{aligned}
$$
These choices give $B\ge 2^{-32} Z^{a_0} N^{c_0}$. Set
$$
 \begin{aligned}
 V&=W-a_0s,\qquad T=mr/2-J+c_0s-V/6,\\
 P_*&=(32+2e)s+r\big(d/16+(r-1)/4+m/2\big).
 \end{aligned}
$$
Writing $T=T_0+T_1d+T_2d^2$, the [35 rows of exact arithmetic](kernel-padding.csv) give $T_2\ge0$ and strictly positive coefficients in $d-120$ for both $V$ and
$$
                   32V-P_*+\min(0,T_0)d+\min(0,T_1)d^2 .
$$
These finite checks can be reproduced by the formulas in [the replay guide](REPLAY.md). Only $e=3,4$ at $t=1$ give $T_2=0$. Their $T$ are $5/24-5d/16$ and $1/3-d/3$. As $\log_2 N\le d$, the displayed strict inequality implies $32V-P_*+T\log_2 N>0$. By (2) this proves the projected norm inequality (6) of note 155. Lifting the row gives a second polynomial coprime to $C$. Intersect and verify. The complexity proof in that note applies here since the projected degree is linear in $b$.

For $Z\le b^K N^{1/6}$ subdivide the longer axis into translated boxes with integer radii at most $\lfloor H_{\max}/(2^{32}b^K)\rfloor$. Choose them inside the original interval, allowing overlaps at the end. Translation with this containment never increases the scaled 1-norm in (1). When the radius is zero enumerate the polynomially many choices for this single coordinate and use the one-variable algorithm. This is a bit-complexity bound with substantial constants.

## 5. Why the cofactor supplies the line

In the rank-two slice of [note 150, section 4](150-cofactor-boxes.md) let $s_1$ be the scaling of the cofactor coordinate. It is at most $X=2^w\le2\sqrt N$. The chosen rational point of the slice has first coordinate between zero and $X$ in original units. The two reduced basis vectors have scaled lengths at most $2\gamma_i\le0.04$. Rounding the free coordinates changes the cofactor by at most $0.04s_1$. Each integer slope $f_i$ of the resulting affine form satisfies
$$
                 |f_i|H_i\le 2\gamma_i s_1(11/\gamma_i)
                             =22s_1 .
$$
Consequently its scaled 1-norm is at most $X+44.04s_1\le 91\sqrt N$. This proves (1) directly, including boxes that extend beyond the original tile. At a true retained divisor the affine value is the cofactor itself, which has the required gcd size. A constant zero form cannot represent it.

Use the covering algorithm with the new count bound (3) and rank-two product cutoff $2^{20}b^K N^{1/6}$. Compare using sixth powers. The rank-three case remains excluded under (3) since $1/6<1/4$ and the first interval test already handles small widths. Every other retained slice is covered by the product bound in note 150, the one-variable algorithm, or a constant gcd. Absorb $2^{20}$ into the subdivision. The no-split answer is yes only after all relevant tiles are settled. A proper divisor settles the decision directly by the two prime valuations. This proves (3).

## 6. Experimental checks and limits

The [ten degree-ten systems](kernel-tenth.csv) use constructed small integer lines with $Z^6\le N$ and $Z^{48}>N^7$. We tried the first two ordinary degree-ten rows at order three directly, without the subdivision in the proof. They were coprime and recovered the designated point and divisor on all ten. Only one pair, on a 384-bit input, met the sufficient norm test on both rows. The other nine successes were verified by the resulting gcd. The norm estimates would not have guaranteed them. These systems came with constructed information about the hidden factor.

The [twelve constructed smooth cubics](kernel-cubics.csv) verify the plane covolume, both length comparisons, divisibility on restriction, nonvanishing of the restriction, the coefficient bound (7), and the directional estimate. They have known integer points. On every example the derivative was too large for the sufficient one-power norm test. These are checks of inequalities, with **zero** recoveries by that shortcut. They do not exercise the large projected lattice.

In the [small count census](kernel-screen.csv), 9,271 additional mixed queries had $M^{48}>N^7$ and $M^6\le N$. Their 7,011 yes and 2,260 no answers all agreed with independent prime-base carries. Of those queries, 4,533 had surviving span greater than $N^{1/4}$. Across the successive bare exponents, 32,687 of 1,803,910 mixed queries now satisfy the size condition. This is a threshold comparison on enumerated small sets. It gives no timing or success rate for a full implementation.

The dense family of [note 150, section 7](150-cofactor-boxes.md) has $M\ge 2^w/32$ and still escapes (3). An arbitrary modular form need not come with a representative satisfying (1). The argument gives no general handling of unequal prime widths or multiplicities. The universal classical polynomial-time problem is open. The proofs are research derivations, without formal verification or a priority claim.
