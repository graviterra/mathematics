# How many rivals can hide a large margin?

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A finite experiment uses integer counts of probes. How many rival profiles
does it take to leave **every** such experiment a prescribed distance
below the margin attainable with a real probe mixture? Two finite bounds give the same
binary entropy term. One applies already to words of exactly the budgeted
length. The construction covers every shorter length too.

## A cost measured by the number of rows

Subtract the root's score on each of the $d$ probes from each rival's score.
Call the resulting rows $v_1,\ldots,v_m\in\mathbb R^d$, with $d,m\ge1$.
Require $v_{ij}-v_{i\ell}\le1$ for every $i,j,\ell$.
Rows may be shifted independently without changing this range condition.
The root's margin on frequency $w$ is $-\max_i v_i\cdot w$.

Fix an integer budget $N\ge1$ and $0<x<1$. Put

$$
 I(x)=\frac{(1+x)\log(1+x)+(1-x)\log(1-x)}2,
 \qquad a(x)=\frac{\log(1+x)-\log(1-x)}2 .
$$

All logarithms are natural. The gap we ask for is $xd/(4N)$ per copy.

**Necessary cost.** Suppose there is a real probability vector $w$ with
$v_i\cdot w\le L$ for every row. Suppose every nonnegative integer vector
$p$ of sum $N$ satisfies $v_i\cdot p\ge NL+xd/4$ for some $i$. Then

$$
 \boxed{\log m\ \ge\ d I(x)-a(x)\sqrt d.}
$$

This [bound](../../../TetraStereo/Replication/MarginEntropy.lean)
also holds for any larger gap. For a direct integer consequence, when
$d\ge100$ and the total gap is at least $3d/20$, the theorem
`three_fifths` gives $25^d m^2\ge32^d$.

**Sufficient cost.** Suppose $d\le2N+1$ and $d(1-x)\ge8$. For every
integer $m$ satisfying

$$
 \boxed{m>8d^9\exp(d I(x))}
$$

there are $m$ rows of range at most one and a real frequency $w$ with
$v_i\cdot w=0$ for every $i$. For every count vector $p$ of sum $n$ with
$1\le n\le N$, some row satisfies

$$
 N(v_i\cdot p)\ge n\,xd/4.
$$

See [`entropy_construction` and `Through.forced`](../../../TetraStereo/Replication/MarginScores.lean).
Both estimates use the same $x$ and $d$, including in odd dimensions.

The previous project notes `MARGINS.md` and `DEEP-MARGIN-LEVELS.md` in the
local `output/replication-reconstruction` archive discuss the extremal
loss and the exponential order of the number of rivals needed for a fixed
fraction. Here the two bounds specify the exponent's dependence on the
gap with explicit finite errors. The count is of rows available to the
designer. The construction allows repetitions and makes no claim that
every row is indispensable, that every singleton is closed, or that the
root wins at $N+1$. The estimates leave room between the two finite
thresholds. There is no optimality claim for the polynomial prefactor.

## Why the lower bound holds

Center each row at its minimum plus $1/2$ and multiply it by two to get
a row $b_i$ in $[-1,1]^d$. Row shifts cancel in comparisons at equal
total count. Write $Nw_j=h_j+r_j$, with $h_j$ integral and
$0\le r_j<1$. We must choose which remainders to round up.

For $a>0$ track the potential $P(u)=\log\sum_i\exp u_i$ of the score
errors, in units of $2a$ times the centered rows. At a coordinate of
remainder $r$, write $s=1-r$ and let $b$ be its column. The key
[one-coordinate inequality](../../../TetraStereo/Replication/MarginPotential.lean)
for $0<r<1$ is

$$
 rP(u+2asb)+sP(u-2arb)\le P(u)+\log\cosh a .
$$

The upper bound is attained at $r=s=1/2$ with equal initial scores and
a column with entries $1,-1$, as proved by `round_cost_attained`.

For its proof set $D(t)=\sinh(2at)/(2t\sinh a)$. The exponential chord
on $[-1,1]$ bounds a weighted sum of the two exponentials using
coefficients $rD(r),sD(s)$. The terms linear in the column entries cancel
by the addition law for $\sinh$. To pass back to logarithms one needs
$r\log D(r)+s\log D(s)\ge0$. Convexity of $\sinh$ on the positive
half-line gives both monotonicity of the ratio used here and
$D(r)D(s)\ge1$. The larger weight multiplies the larger logarithm.

Track also $k$ times the square of the total rounding error, for
$k=2a/\sqrt d$. The extra cost in the weighted average is at most $k/4$.
At each step at least one choice costs at most this combined average.
After all steps, enlarge or shrink the selected set to the prescribed
size $\sum_jr_j$. An increment above the floor is allowed even at zero
remainder. Correcting an error of $t$ counts costs at most $2a|t|$
in any row. The [balanced subset proof](../../../TetraStereo/Replication/MarginRounding.lean)
uses $2a|t|+dk/4\le kt^2+a\sqrt d$.

Thus one exact-length word satisfies **all** inequalities

$$
 4a\,v_i\cdot(p-Nw)\le \log m+d\log\cosh a+a\sqrt d.
$$

Compare with the required blocking row and choose $a=a(x)$.
The identity $xa(x)-\log\cosh(a(x))=I(x)$ gives the lower bound.

## Why sign rows suffice

A sign row captures a fraction $u$ in direction $y$ if
$\sigma\cdot y\ge u\sum_j|y_j|$, where $\sigma\in\{-1,1\}^d$.
There are three parts to the proof.

1. **Cover finitely many directions.** Start with signs agreeing with
   $y$ and flip exactly $l$. Each coordinate occurs in
   $\binom{d-1}{l-1}$ flip sets. Each flip at $j$ loses $2|y_j|$.
   Thus at least $h$ rows capture fraction $z$ provided
   $2\binom{d-1}{l-1}\le(1-z)(\binom dl-h)$.
   A given nonzero direction is missed by at most $(2^d-h)^m$
   ordered lists of $m$ signs. For $M$ specified nonzero directions,
   $M(2^d-h)^m<(2^d)^m$ therefore guarantees a
   [single successful list](../../../TetraStereo/Replication/MarginCover.lean).
2. **Cover every direction.** Scale the one-norm to $R$ and round to
   a half-shifted grid with $2R+1$ choices per coordinate. The error is
   at most $1/2$ in each coordinate. The [grid estimate](../../../TetraStereo/Replication/MarginCube.lean)
   allows a decrease $d/R$ in the captured fraction. Take $R=d^2$.
   The [binomial estimates](../../../TetraStereo/Replication/MarginBinomial.lean)
   first raise the target from $x$ to $u=x+2/d$ and select
   $l=\lfloor d(1-u)/2-1\rfloor$. Use $z=1-(2l+1)/d$ and
   $h=\lfloor\binom dl/d\rfloor$ for $M=(2d^2+1)^d$ grid points.
   With $t=1-2l/d$, the modal term of the expansion of
   $((1-t)+(1+t))^d$ gives $2^d\le(d+1)\binom dl\exp(dI(t))$.
   The change in $I$
   over the two small shifts is controlled by a logarithmic tangent
   inequality. This yields the displayed sufficient count.
3. **Turn directions into scores.** Put weight $1/(2N)$ on every
   coordinate except one and the remaining mass on that coordinate.
   At a word of length $n\le N$ every ordinary coordinate of $p-nw$
   has magnitude at least $n/(2N)$. At least $\lfloor d/2\rfloor$
   of them have the same sign. Since the coordinates sum to zero,
   $N\|p-nw\|_1\ge n\lfloor d/2\rfloor$.
   For each sign row use $v=(\sigma-(\sigma\cdot w)\mathbf1)/2$.
   The extra $2/d$ in $u$ covers the odd-dimensional rounding loss.

## Verification

The seven Lean files linked above contain the finite statements and their
proofs in namespace `Replication.Margin`. The two endpoints are
`entropy_bound` and `entropy_construction`. All seven files passed the
focused bounded build and independent Lean kernel replay from the same
source bytes. The 22 axiom inspections reported only members of
`propext`, `Classical.choice` and `Quot.sound`. The proof of existence
counts lists. It does not compute an explicit table at the stated size.
