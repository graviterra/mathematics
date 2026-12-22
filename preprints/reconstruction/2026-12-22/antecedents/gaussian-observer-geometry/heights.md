# Two height laws from replication

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Stronger proof available.** [Heights and Gaussian shifts in the filtration axioms](../pdf/context-and-heights.pdf) gives a second proof in Sections 1–3 using only (O1) and (O2) on the underlying field structure. In particular, (O2) implies (O5). The argument below retains the original two-copy reduction. The [source](../pdf/context-and-heights.tex) includes the strengthened rank and equality statements.

**Theorem.** In every object over a field in [Definition 4.1 of *Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11), let $(v,x,\beta)$ be a full system as in [Definition 7.2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=18). Then

1. $\beta\mapsto J(v,x,\beta)$ is convex.
2. For any admissible $z$ supported away from all the $x_i$,
   $$
   J(v,(x_i+z)_i,\beta)=J(v,x,\beta).
   $$

This gives a written answer to [Question 1 in §18](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=54). The proof uses no arithmetic realization or matrix independence assumption (A2). It allows arbitrary signs of jump times and arbitrary overlap among the original columns. It gives no existence theorem. There is no Lean check of this note.

## 1. Interpolation in arbitrary arity

We use the [rank interpolation proof, §1](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md#1-interpolation-in-the-rank-lattice). Use $\dim$ without normalization on $W^\kappa$, of mass $m=|\kappa|$. Equivalently, normalize by $m$ and multiply all pairings and squared distances by $m$. The zero arity case is immediate. For flags $P,Q$ of finite second moment let $[P,Q]$ be the integral of the product of their scores in their two-flag rank measure, specified by
$$
 \mu([a,\infty)\times[b,\infty))=\dim(P^a\cap Q^b).
$$
The integral of the squared difference is $d(P,Q)^2$. For $0\le s\le1$ the interpolation $M_s(P,Q)$ has score $(1-s)p+sq$ on this grid. Put $P\boxplus Q=2M_{1/2}(P,Q)$. We need three facts.

* Increasing affine scores of the same two coordinates, with nonnegative slopes, have their joint rank law on that grid. This includes $p+tq$ for all $t\ge0$.
* For every flag $R$,
  $$
    [R,M_s(P,Q)]\ge(1-s)[R,P]+s[R,Q].                 \tag{1}
  $$
  In particular, $[R,P\boxplus Q]\ge [R,P]+[R,Q]$.
* The interpolant is the unique constant-speed metric segment. Direct sums of interpolants are interpolants, since two-cut intersections split in the direct sum and squared distances add. Translating endpoint scores by constants translates the interpolated score by the affine interpolation of those constants.

For clarity, these facts use only finite mass. For finite chains take their common rectangle grid. The spans of upper sets have ranks equal to their cell masses by the two-chain decomposition. One can choose ordinary vector-space complements to predecessor sums in each rectangle. No rank of a chosen complement is needed. For a fixed distinguished $U$, the function $E\mapsto\dim(U\cap V_E)$ on upper sets is supermodular, where $V_E$ is the corresponding span. Charge each cell its increment in decreasing interpolated score order, placing predecessors first at ties. These charges dominate the function on every upper set, since deleting earlier cells only decreases increments. They agree on prefixes and on the whole grid. Summation by parts gives (1) first against the indicator flag of $U$ and then against an arbitrary finite flag. The lowest score may be negative since the total masses agree.

For general flags use rounded and clipped grids converging in second moment. Real interpolated upper cuts are decreasing limits of joins of rational rectangles whose interpolated corner scores exceed the threshold minus $1/n$. Countable joins here are increasing limits of finite joins. Nested limits preserve the required ranks by (D5) and modularity, including boundary atoms. The squared norm identity on the grid and (1) give
$$
 d(R,M_s)^2\le (1-s)d(R,P)^2+s d(R,Q)^2-s(1-s)d(P,Q)^2 .
$$
For finite flags, optimizing the nonnegative right side gives the triangle inequality, which passes to all flags by simultaneous rounding in their pairwise laws. The rounded interpolants converge by the same two-coordinate grid law, so the displayed bound passes to general flags and forces uniqueness by testing a candidate segment point. Polarization gives continuity of pairings. We also use
$$
 |[R,P]-[R,Q]|\le\|R\|d(P,Q),                          \tag{2}
$$
which follows by bounding $0\le d(P,Q\boxplus tR)^2$ from above using (1), optimizing in $t>0$ and interchanging $P,Q$.

## 2. A flat for fixed disjoint paths

For fixed paths $z_1,\ldots,z_r$ on mutually disjoint blocks and $c_j\ge0$ put
$$
 T(c)=F\left(\sum_j c_j z_j\right),\qquad h_j=\|z_j\|^2 .
$$
A zero coefficient omits its path. We claim
$$
 [T(c),T(d)]=\sum_j h_j c_j d_j.                         \tag{3}
$$
Indeed squared norms add on disjoint supports by Proposition 3.5 and (O2). The sum norm identity and (O5) imply zero pairing across such supports. Repeated (1), (O4) and (O5) make the excess of the left side over the right side nonnegative. Regrouping here takes place among disjoint **paths**, so no general associativity of $\boxplus$ is presumed.

With all other coordinates fixed, (O5) identifies a coordinate ray with $F(u)\boxplus tF(z_j)$ for a fixed $u$. The two-coordinate grid makes every segment of this ray a metric interpolation. Thus (1) makes the excess separately concave in each coordinate of both arguments. A nonnegative concave function on the whole half-line is nondecreasing, since a negative secant would eventually force negative values. With $e_j=\max(c_j,d_j)$ the excess is therefore at most its value at $(e,e)$, which is zero by the norm formula. This proves (3), including zero weights and degenerate paths. Polarization and uniqueness of segments identify **every** affine coefficient segment with metric interpolation.

## 3. The kernel measures the entire height loss

Write $N=\ker(v:W^\kappa\to W^\rho)$ and let $Y$ be the flag with cuts $Y^b=\bigoplus_i F(x_i)^{b-\beta_i}$. Here shifts translate scores. They are distinct from path lifts. The indicator flag $\mathbf1_N$ has score $1$ on $N$ and $0$ on the quotient. Thus
$$
 [Y,\mathbf1_N]=\int_{\mathbb R}\left(\dim(N\cap Y^b)-\dim N\,1_{b<0}\right)\,db.
$$
This is the first moment in the two-flag law restricted to the indicator event. Fullness gives surjectivity and $\dim N=m-|\rho|$. By (D3) the rank of the column sum at $b$ is $\dim Y^b-\dim(N\cap Y^b)$. Subtract the corresponding baseline terms, integrate and use centering of all the path scores to obtain
$$
 \boxed{J(v,x,\beta)=\sum_i\beta_i-[Y,\mathbf1_N].}       \tag{4}
$$
All first moments are absolutely integrable after the indicated baseline subtractions by the second moment bounds.

As $\beta$ moves along any segment, $Y$ moves along a metric segment by §1. Thus (1) and (4) prove convexity. More generally one may simultaneously vary each column's nonnegative coefficients in any fixed list of disjoint paths for that column, by (3). Different columns may use different lists.

## 4. Two copies force equality

For a common disjoint path $z$, let $Z=F(z)$, $t\ge0$ and
$$
 f(t)=J(v,(x_i+t z)_i,\beta).
$$
It is convex by §3. Write $Y(t)$ for its direct sum flag, and $Z^{\oplus m}$ for $m$ copies of the same flag on the coordinate summands. By (3) and centering,
$$
 d(Y(t),t Z^{\oplus m})^2=\sum_i\left(\|x_i\|^2+\beta_i^2\right).
$$
Indeed the score difference before translation is exactly the original score in each two-coordinate grid. With common input $tZ$ and zero shifts the image at each cut is the whole product of that cut in the output arity by fullness. The resulting height is zero by centering. Thus (2) and (4) give
$$
 |f(t)-\sum_i\beta_i|\le
 \sqrt{\dim N}\left(\sum_i(\|x_i\|^2+\beta_i^2)\right)^{1/2}.
$$
A convex function bounded above on a whole half-line is nonincreasing.

Take a fresh copy $z'$ disjoint from $z$ and all original columns. Replacing $z$ by $z'$ leaves $f(t)$ unchanged by (O1). In each column the midpoint of those two systems has path $x_i+(t/2)z+(t/2)z'$ by (3). Replicate the original support union once and the $z$ block twice in (O7), starting with weight $t/\sqrt2$ on $z$. The resulting weights are $t/2,t/2$. This preserves every integrand rank at thresholds $b-\beta_i$. Convexity therefore gives
$$
 f(t/\sqrt2)\le \tfrac12(f(t)+f(t))=f(t).
$$
Monotonicity gives the reverse inequality. Iterating gives $f(t)=f(2^{-n/2}t)$. At the endpoint,
$$
 |f(s)-f(0)|\le\sqrt{m\dim N}\,s\|z\|
$$
by (2)–(4). Taking $n\to\infty$ proves the second assertion.

The arithmetic average of the two copied paths and the normalization that preserves the rank data differ by exactly $1/\sqrt2$. This turns a one-sided convexity statement into an identity.

