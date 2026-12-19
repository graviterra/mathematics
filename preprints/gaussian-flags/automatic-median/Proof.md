# A selector and two controls

We prove [automatic median overlap](README.md). Use bit entropy. Write a positive observation and its unit-time flag with the same letter. Write $\boxplus$ for the flag sum, twice the metric midpoint. For a fair-bit pair let $f(u)$ be its flag distance when its answers disagree with probability $u\le 1/2$. The joint table determines that distance by relabeling after adjoining spectators.

The proof gives, for every $k\ge1$,

$$
                    f(16^{-k})\le 16\,2^{-k/2}.
$$

The constant is inessential. The point is that the right side goes to zero without using any unequal-block observation.

## Rules used

* The rank pairing $[U,V]$ polarizes squared distance. It is superadditive in either argument under $\boxplus$. If $M$ is the midpoint of $U,V$, then
  $d(Z,M)^2\le (d(Z,U)^2+d(Z,V)^2)/2-d(U,V)^2/4$. The sum is 1-Lipschitz in each argument. See [the metric proof](../absolute-independence/REDUCTION.md).
* Comparable positive observations have squared distance equal to the difference in entropy. Inside a single system of independent coordinates, weights add coordinate by coordinate, and the pairing is the entropy-weighted dot product. Indeed on finite cut grids the independent coordinates have the product cell law by (A2), successively grouping the preceding coordinates into one block. Their sums are read by adding the scores, by the rectangle formula and monotone limits in [the product argument](../threshold/Extension.md#1-necessity-and-equal-counts). Equivalently, interpolation in the product chart gives these sums. This handles **repeated** coordinates in a sum, where disjoint addition alone would not apply.
* Every observation used below is uniform at every level. A relabeling may depend on an already revealed context. All auxiliary blocks can be supplied as fresh coordinates. We only identify two experiments after an explicit permutation or after adjoining unused coordinates.

## 1. One exceptional context

Let $C$ be uniform on $q\ge2$ labels, one of which is zero. Independently take a fair bit $P$ and a supply of independent fair bits $X_1,X_2,\ldots$. Write $E=\{C=0\}$. Compare

$$
 B=(C,P),\qquad A=(C,\ X_1\text{ on }E,\ P\text{ elsewhere}).
$$

We will bound $d(A,B)$. For a positive integer $t$ let $X$ consist of the first $t$ auxiliary bits and $Y$ the next $t$. Define

$$
 W_t=B\boxplus \tfrac1t X,\qquad
 V_t=B\boxplus \tfrac1t (X\text{ on }E,\ Y\text{ elsewhere}).
$$

The last parenthesis denotes one block of $t$ bits. The two blocks $X,Y$ can be exchanged off $E$ without changing $A,B$ or $W_{2t}$. Thus both flags have the same distance $r_t$ from $A$. We have $r_1=1$ because $W_1=(C,P,X_1)$ refines $A$ by one bit. By the product law,

$$
 d(B,W_t)^2=1/t,\qquad
 d(W_{2t},W_t)^2=d(W_{2t},V_t)^2=1/(2t).
$$

### The selector inequality

Put $b=H(B)$. Take $q$ fresh independent $t$-bit blocks $Z_j$, independent also of $B$. Write $S=B\boxplus Z_C/t$ and $S_j=B\boxplus Z_j/t$. For each $j$, $[S,S_j]=[V_t,W_t]$. Indeed, after sending label $j$ to zero, put the fixed block first. In every other context put the selected block second. The remaining unused blocks are spectators.

The sum of all $S_j$ reads $B$ with weight $q$ and every block with weight $1/t$. In each context move the selected block to first place. This preserves the sum, since its lower layer keeps all the blocks. Now $S$ and the sum are in one product chart. Superadditivity gives

$$
 q[V_t,W_t]\le [S,\boxplus_j S_j]=qb+1/t.
$$

Both squared norms are $b+1/t$. Therefore

$$
                 d(V_t,W_t)^2\ge \frac2t(1-1/q). \tag{1}
$$

Only one selector is used. The selected block is **not** assumed independent of the fixed block.

### Doubling

Let $M$ be the actual metric midpoint of $W_t,V_t$. Apply the midpoint inequality with test points $A$ and $W_{2t}$, using (1).

$$
 \begin{aligned}
  2t\,d(A,M)^2 &\le 2t r_t^2-1+1/q,\\
  2t\,d(W_{2t},M)^2 &\le 1/q.
 \end{aligned}
$$

Thus with $x_t=\sqrt t\,r_t$ and $h=1/\sqrt q$,

$$
                x_{2t}\le\sqrt{2x_t^2-1+h^2}+h .
$$

If $x_t\le L$ and $L\ge1$, the right side is at most $2L-1+2h$. Squaring the comparison for the radical leaves the nonnegative quantity $2(L-1)^2+2h(2L-1)$. Since $x_1=1$, induction gives $x_t\le1+2(t-1)h$ for powers of two. Take $t=2^k$ and $q=t^2$. Then

$$
             d(A,B)\le r_t+1/\sqrt t\le4/\sqrt t. \tag{2}
$$

## 2. Cancel the controls

Take independent uniform $q$-label controls $C,D$ and a fresh fair bit $X$. Write $Y$ for $X$ flipped exactly when $C=D=0$. Both $(C,D,X)$ and $(C,D,Y)$ are independent coordinate systems for the same full observation $T$.

Compare $(C,X)$ with $(C,Y)$ through $(C,J)$, where $J$ reads $X$ off $C=0$ and a new independent fair bit on $C=0$. Each edge has distance $d(A,B)$ by the previous experiment. For the second edge this uses that $Y=X$ off that context and that $Y$ is fair and independent of the fresh bit within it. The same argument holds for $D$.

Discard the unused spectator when computing the following two sums on the original support. In their respective independent coordinate systems,

$$
 \begin{aligned}
 (C,X)\boxplus(D,X)&=X\boxplus T,\\
 (C,Y)\boxplus(D,Y)&=Y\boxplus T .
 \end{aligned}
$$

Adding the full-support flag preserves distances by (O6). The two Lipschitz estimates for the sum therefore give

$$
 f(q^{-2})=d(X,Y)=d(X\boxplus T,Y\boxplus T)\le4d(A,B)\le 16/\sqrt t .
$$

The common support here contains just $C,D,X$. This is why the independent bit used for the triangle does not enter the shift.

## 3. The median

The mismatch probability is positive, $q^{-2}=16^{-k}$. The two questions are distinct even after exchanging the names of the answers. As the distance tends to zero the Gaussian angle tends to zero, so the median intersection rank tends to $1/2$. No intersection can exceed that value. For continuity at all small rational mismatches, $f(r)\le2f(u)$ when $r\le2u$ by flipping a common bit on two spectator events of mass $u$ differing on mass $r$. See [the median proof](../threshold/Median.md#1-why-a-supremum-controls-every-small-flip).

The argument leaves all matrix independence identities unchanged. Only now do we invoke [extension](../threshold/Extension.md). As a check, once arbitrary paths are available the [conditional meet law](../threshold/Geometry.md#2-the-meet-law-follows-from-uniform-products) gives the exact value $d(A,B)^2=2/q$ for these experiments. That stronger identity was not used above.

## Formal interface

The product calculations above provide the fields of [Geometry and Split](lean/TetraStereo/Combinatorics/Selector.lean). In particular the equality called **chain** concerns the single selector and the all-block sum. It assumes no estimate on the pairing of two different blocks selected by the observations. [Ladder and Controls](lean/TetraStereo/Combinatorics/AutomaticMedian.lean) record the relabelings, distances on chains, two product sums and the full-support isometry. The Lean proof derives (1), the dyadic bound, (2), the cancellation estimate and the conclusion from these inputs and the [Gaussian comparison data](lean/TetraStereo/Combinatorics/Median.lean).
