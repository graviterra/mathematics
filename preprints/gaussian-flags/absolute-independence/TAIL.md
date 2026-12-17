# Looking above the median improves the median obstruction

**Claim and scope.** In a rational model satisfying the three-bit linear fragment of the [Gaussian, midpoint and independence axioms](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11), the median gain $d=\alpha+\beta$ satisfies
$$
 68d^2+15d-1\ \ge 0,\qquad
 d\ \ge\ \frac{\sqrt{497}-15}{136}=0.05362865\ldots .
$$
This uses a common sum flag for every pair on a binary line. It adds a hypothesis to [the pencil test](PENCILS.md). It therefore does not apply automatically to the [independence construction](REPAIR.md). The filtration and probability argument below is a written proof.

## A rank calculation for a sum flag

Let $X,Y,Z$ denote the positive singleton flags of a binary basis of three readings. Use lower-case $x,y,z$ for their binary labels. Thresholds are in standard-deviation units. In probability expressions the same letters denote independent standard Gaussian variables. Only pair coordinates and the indicated independent cuts are used. No common classical joint law on seven readings is assumed.

For a real $t$ form the increasing join of finite sums of rectangles $X^i\cap Y^j$ where $i,j$ are rational and $i+j>t$. Call the result $M^t$. Each finite pair of chains splits simultaneously as ordinary subspaces by choosing successive complements in a grid of intersections. The valuation of a union of upper grid rectangles is given by ordinary inclusion and exclusion of their probabilities. Indeed the coordinate decomposition makes their finite lattice distributive, and (A2) gives the rank of each rectangle. No complement is required to be distinguished. The same proof works after intersecting with a coordinate step. Increasing limits preserve ranks and intersections with fixed spaces in the rank metric by modularity. Consequently $M$ has the law of $X+Y$ and its joint ranks with either input are those of the corresponding classical pair. Left continuity follows from nesting, the continuous sum law and strictness of rank. The endpoints and finite second moment follow from that law too.

Now $M/2$ is at half the distance from each input because squared distances are mean squared differences under pair laws, by Lemma 2.8 of the linked source. Test the midpoint inequality for the actual midpoint against $M/2$. Its right side is zero. Therefore $M=X\boxplus Y$. By (O5) and binary relabelling, this is the same $M$ for every two points of the line $xy$. The proof avoids any assumption of simultaneous splitting of three arbitrary flags.

## A conditional grid calculation

Let $B$ be constructed on the $xz$ line, and put $C=B\cap Y^0$. For any threshold $t$,
$$
 \dim(C\cap M^t)=\int_{y\ge0}\dim(B\cap X^{t-y})\,d\gamma(y),
$$
where $\gamma$ is the standard normal law. In particular this is a convolution identity for dimensions, without a tensor-product assumption on the ambient space.

To prove it, first clip the summands defining $M^t$ by $Y^0$. This computes their sum intersected with $Y^0$ by the two-chain argument. For a finite staircase write the result as $\sum_i A_i\cap V_i$ with the $X$ steps $A_i$ decreasing and the clipped $Y$ steps $V_i$ increasing from $V_0=0$. For each $V_i$, intersection with $V_i$ preserves all sums of $xz$ constructions by (A2) and modularity as in the pencil proof. The same holds with the two supports exchanged.

In the quotient by $B$, the new rank from the $i$th rectangle is at least its rank modulo $B+V_{i-1}$. The latter equals
$$
 [\dim A_i-\dim(A_i\cap B)]\,(\dim V_i-\dim V_{i-1}).
$$
Indeed
$$
 (A_i\cap V_i)\cap(B+V_{i-1})=
 ((A_i\cap B)\cap V_i)+(A_i\cap V_{i-1}).
$$
For this equality, $A_i\cap(B+V_{i-1})=(A_i\cap B)+(A_i\cap V_{i-1})$ by comparing dimensions using (A2) for $A_i,B,A_i+B,A_i\cap B$. Intersect with $V_i$ and apply modularity. The full staircase rank is the sum of $\dim A_i\,(\dim V_i-\dim V_{i-1})$. Subtracting the lower bound on the quotient yields an upper bound for its intersection with $B$. The matching lower bound is the staircase with $A_i$ replaced by $A_i\cap B$. Pass to increasing limits. The tail $\dim(B\cap X^v)$ is continuous since its increments are bounded by those of the Gaussian tail. This proves the identity.

## A residual recovered by comparing three choices of outside point

Write $B_{xy}=X^0\cap Y^0\cap F_{x+y}^0$, where $F_{x+y}$ denotes the positive singleton of the binary sum. Define
$$
 b=\tfrac14-\alpha,\quad
 a=\tfrac12 b-\dim(B_{xy}\cap B_{xz}).
$$
The second quantity is nonnegative by outside independence. Relabelling makes it common to every pair of distinct lines. The three spaces $C_1=B_{xy}\cap Z^0$, $C_2=B_{xz}\cap Y^0$, $C_3=B_{yz}\cap X^0$ each have dimension $b/2$ and any two meet in dimension $b/2-a$. Intersecting them with the same test space changes the rank difference by at most $a$ from zero. In particular for $v\ge0$,
$$
 \tfrac12\dim(B_{xz}\cap X^v)=\dim(C_2\cap X^v)
 \le \dim(C_3\cap X^v)+a=b\Pr(X\ge v)+a.
$$

Take $t\ge0$, $s=\Pr(X+Y\ge t)$ and $P=\Pr(X,Y\ge0,\ X+Y\ge t)$. Rotating to $(X+Y)/\sqrt2,(X-Y)/\sqrt2$ gives $P=s-s^2$. Indeed the omitted probability is twice the integral of the standard upper tail against the normal density above $t/\sqrt2$. The same computation gives $\Pr(X\ge0,X+Y\ge t)=s-s^2/2$.

Let $b_t=\dim(B_{xy}\cap M^t)$. Applying the conditional rank identity with $B=B_{xz}$ gives
$$
 \tfrac12 b_t=\dim(C_1\cap M^t)
 \le\dim(C_2\cap M^t)+a\le 2bP+2a .
$$
In the last step use $2b\Pr(X\ge\max(0,t-y))+2a$ as a bound for $\dim(B_{xz}\cap X^{t-y})$ on $y\ge0$. For negative cutoffs the intersection has dimension $b$.

For the lower bound take the two pairs $(x,y)$ and $(x,x+y)$. Each pair of median steps intersected with $M^t$ has rank $P$. Their sum is contained in **$X^0\cap M^t$**, retaining one more constraint than the whole sum flag. Their intersection is precisely $B_{xy}\cap M^t$. Thus
$$
 s-\tfrac32s^2=2P-(s-s^2/2)\le b_t\le 4bP+4a.
$$
Equivalently $a\ge\alpha s-(\alpha+1/8)s^2$. Taking $s=4\alpha/(1+8\alpha)$ gives
$$
 a\ge\frac{2\alpha^2}{1+8\alpha}.
$$
When $\alpha=0$ use nonnegativity. Otherwise this choice lies strictly between zero and one half.

The same computation applies to annihilators with time reversed, giving $a^*\ge2\beta^2/(1+8\beta)$. Here are details of this dual step. Each reversed step is $(X^{-v})^\perp$, with transported rank $1-\dim X^{-v}$. Continuity of the marginal avoids endpoint discrepancies. Finite grid upper sets dualize to complementary lower sets, since finite sums and intersections swap under annihilation. Reflecting the two grid coordinates therefore sends the sum half-plane to the reversed sum half-plane up to a Gaussian-null boundary. Passing to the rank limit gives the required common sum flag for the reversed readings. Independence for a line construction and a single outside step follows by complementing their sum rank. These are all the dual identities needed here.

## Returning to the median

Retain the true pair overlap in [the pencil bound](PENCILS.md). In two pencils the cost drops from $\delta$ to $\delta-a$. In the third keep the estimate involving the fourfold intersection $c$, as in that proof. This strengthens the first inequality (3) by $2a$ on the right, and its dual by $2a^*$. Their sum and the paired budget give
$$
 19d\ge 1+8(a+a^*),\qquad
 a+a^*\ge\frac{d^2}{1+4d}.
$$
The second inequality follows by weighted Cauchy–Schwarz with weights $1+8\alpha$ and $1+8\beta$. Clearing the positive denominator gives the claimed quadratic. No optimality claim is made.

## Sharpening the bound by retaining the saturated tail

The step above that used $2a$ on all $y\ge0$ paid for an error even at $y\ge t$, where the cutoff already lies below zero. On that part the conditional rank equals $b$ exactly. Write $Q=\Pr(Y\ge t)$. The upper bound on $b_t/2$ improves to
$$
 2bP+2a(1-Q).
$$
One $a$ comes from changing $C_1$ to $C_2$. The other term is $2a(1/2-Q)$ from the integral. Thus
$$
 \alpha s-(\alpha+1/8)s^2\le a(1-Q).
$$

In fact $Q\ge2s^2$. Rotation of two independent standard normals gives $s^2=\Pr(V\ge t+|W|)$ for independent standard normals $V,W$. Given $V\ge t$, the density of $V-t$ relative to a half-normal density is proportional to $\exp(-tx)$ on $x\ge0$. This nonincreasing ratio implies stochastic domination by the half-normal, by splitting the density difference at its sign change. Its chance of exceeding the independent $|W|$ is therefore at most one half.

Apply the same bound in the dual at the same $s$. Add and use $19d\ge 1+8(a+a^*)$. For all $0\le s\le1/2$,
$$
 19d-1-8ds+(4-30d)s^2\ge0 .
$$
The endpoint zero follows by continuity. If $d\le1/10$ take $s=4d/(4-30d)$, which lies in the allowed interval. Clearing the positive denominator yields $293d^2-53d+2\le0$. If $d>1/10$ the resulting lower bound already holds. In either case,
$$
 \boxed{d\ \ge\ \frac{53-\sqrt{465}}{586}=0.05364529\ldots}.
$$

The [Lean arithmetic](lean/TetraStereo/Combinatorics/AbsoluteHistory.lean) checks the residual, combined inequality and quadratic optimization under the stated quantitative hypotheses. The derivation of those hypotheses from filtrations and the normal tail law is a written proof.
