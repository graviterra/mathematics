# A quantitative extension test at every threshold

A two-bit experiment remembers more than its Gaussian pair laws. Three readings on two fair bits are the first bit, the second bit and their parity. For a common real threshold $a$ let $U_i$ be the three steps of their unit indicator filtrations. Write $q$ for the Gaussian probability of crossing $a$, so every step has dimension $q$. Define
$$
 \alpha=q^2-\dim(U_1\cap U_2\cap U_3),\qquad
 \beta=\dim(U_1+U_2+U_3)-(2q-q^2).
$$
These are the loss in intersection and gain in sum when a third reading is added to the first two. They are nonnegative by independence of each pair.

**Theorem.** In any extension to three fair bits over the rationals satisfying the dimension, relabelling and independence requirements of [Definitions 2.1, 4.1 and 5.2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11),
$$
\begin{aligned}
 (7-3q)\alpha+3q\beta&\ge q^2(1-q),\\
 3(1-q)\alpha+(4+3q)\beta&\ge q(1-q)^2 .
\end{aligned}
$$
In particular at zero threshold, $q=1/2$ gives **$\alpha+\beta\ge 1/28$**. We make no optimality claim. At any threshold the sum of the inequalities gives $(10-6q)\alpha+(4+6q)\beta\ge q(1-q)$.

The [two-bit construction](TWO_BITS.md) gives zero for both numbers at every threshold. This excludes even approximation of its zero-threshold statistics by such extensions. The conclusion extends to any coefficient field in which 2 is invertible. It gives no impossibility claim in characteristic two.

## Proof

Use the seven nonzero binary forms on three independent bits as points $p$, with point spaces $U_p$. Use the seven triples $l$ of forms adding to zero as lines. Write $B_l$ and $D_l$ for the intersection and sum of the three point spaces on $l$. Binary basis changes are permutations of outcomes and preserve all dimensions by (O1). Thus the two defects do not depend on the line.

Every pair can be sent to distinct coordinate bits. Every noncollinear triple can be sent to the three coordinate bits. By (A2), the intersection of an independent triple has dimension $q^3$. For the sum apply independence to the first pair's sum and the third point and use modularity. Its dimension is $1-(1-q)^3$. In fact for a point $p$ outside $l$, a binary basis change puts the whole line on the first two bits and the point on the third. Hence
$$
 \dim(B_l\cap U_p)=q(q^2-\alpha),\qquad
 \dim(D_l\cap U_p)=q(2q-q^2+\beta).
$$
This uses the exact disjoint-support law for constructibles, including sums and intersections. It is where keeping the small correction terms improves the result.

For two distinct lines their $B$ spaces meet in dimension at most $q(q^2-\alpha)$ by choosing an outside point on the second line. If three lines meet at $p$, the sum of their $B$ spaces is contained in $U_p\cap D_l$ for any line $l$ outside $p$, since all lines meet. Adding a third such $B$ to the first two therefore costs at most
$$
 \delta=q(2q-q^2+\beta)-(2-q)(q^2-\alpha)
        =(2-q)\alpha+q\beta .
$$

Index each line by its nonzero normal vector, the points having binary dot product zero with it. Denote the $B$ spaces for normals $100,010,001,110,101,011,111$ by $X,Y,Z,D,E,F,G$ respectively. The triples $(G,D,Z),(G,E,Y),(G,F,X)$ are concurrent individually. Hence
$$
 G'=G\cap(D+Z)\cap(E+Y)\cap(F+X),\qquad
 \dim G'\ge q^2-\alpha-3\delta .
$$
Here the loss from intersecting a subspace of $G$ with $D+Z$ is at most that for $G$, and likewise for the other two intersections, by modularity.

For $g\in G'$ choose $g=d+z=e+y=f+x$ in those sums. Then
$$
 h=g-x-y-z\in T=U_{100}\cap U_{010}\cap U_{001}.
$$
For example $h=d-x-y$ lies in $U_{001}$ since the three normals $110,100,010$ annihilate that point. The other two memberships follow by the same dot product test. Crucially,
$$
 2g=d+e+f-h\in U_{111}+T.
$$
This time all three normals $110,101,011$ annihilate $111$. The integer 2 is an actual scalar of the coefficient field. Dividing by it gives $G'\subseteq G\cap(U_{111}+T)$.

Here is the key cancellation. Put $c=\dim(T\cap U_{111})$. The shared part $D\cap Z$ is contained in $T\cap U_{111}$ since $D$ supplies $001,111$ and $Z$ supplies $100,010$. So for the first concurrent triple in the lower bound, replace the overlap estimate $q(q^2-\alpha)$ by $c$. The first intersection now costs at most $\delta+c-q(q^2-\alpha)$. On the upper side $T$ has dimension $q^3$, and $\dim(G\cap U_{111})=q(q^2-\alpha)$ since $111$ is outside the line of normal $111$. Modularity gives
$$
 q^2-\alpha-3\delta-c+q(q^2-\alpha)\le\dim G'
 \le q(q^2-\alpha)+q^3-c.
$$
The overlap cancels exactly. Rearranging gives the first inequality.

For the second inequality take annihilators inside the algebraic dual, assigning dimension $1-\dim S$ to $S^\perp$. The finite lattice operations swap exactly by elementary linear extension. Independent triple intersection and sum dimensions swap under complementation, as do the defects. For an outside point the same disjoint dimension identities hold since $\dim(S+U_p)=\dim S+q-q\dim S$ for either line constructible. No dual arithmetic object is required. Apply the first calculation with $q$ replaced by $1-q$ and the two defects exchanged. This proves the theorem.

## What can be measured

At threshold zero the sum of three steps minus their intersection must have dimension at least $15/28$, even though every pair has the same sum and intersection dimensions $3/4,1/4$. This distinguishes models that all pass the pair tests. A larger spread only passes this necessary test. It does not supply a consistent system across supports.

A stronger way to combine the two bounds is to weight them by $1+6q$ and $7-6q$ respectively. Both left coefficients then equal 28, giving
$$
 \alpha+\beta\ge\frac{q(1-q)[7-12q(1-q)]}{28}.
$$
Averaging over uniformly chosen tail probability $q$ gives at least **23/840** average defect and **101/280** average spread. Indeed the first two moments of $q(1-q)$ are $1/6,1/30$, and the pair spread is $2q(1-q)$. The sum and intersection ranks vary monotonically with the threshold and are measurable. Equivalently the threshold is drawn from the Gaussian law of one reading.

The [Lean module](lean/TetraStereo/Combinatorics/AbsoluteFanoGap.lean) proves the rational subspace inclusion, the lattice inequality under explicit rank and incidence hypotheses, the dual combination and its specializations. The derivation of those hypotheses from the object axioms, the passage to annihilators and the integral are written arguments.
