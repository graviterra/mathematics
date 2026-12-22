# Graviterra | Why the shear and an ordinary scalar can exchange places

**A short proof from the original example** · [Main conclusions](README.md) · [Exact orbit theorem](CONJUGACY.md) · [Lean checks of the pencil, square and lifting arguments](formal/README.md)

The distinction between a shear and a scalar disappears even if we keep every Gaussian cut **in its original position**. The crux is that an infinite orbit allows a rank test at the shear to be replaced by an average of the same test at rational numbers. With two variables, the same square of rational numbers computes the ranks in both orders.

## Statement

Write $W$ for the rational space in the [seven-reading construction](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md). Its old diagram $D$ consists of the limiting weighted cuts, their finite sums, intersections, rational images and preimages in all arities, and limits in the distance
$$
                  \rho(P,Q)=r(P)+r(Q)-2r(P\cap Q).
$$
Normalize $r(W)=1$. Let $U$ be the tensor shear. Write $M_c$ for ordinary multiplication by $c\in\mathbb Q_2$.

**For all but countably many $c\in\mathbb Q_2$ there is a rational linear involution $J$ of $W$ such that**
$$
 J^{\times n}P=P\quad(P\in D_n),\qquad
                   J U J=M_c,\qquad J M_c J=U.                    \tag{1}
$$
It may commute with all 168 frame permutations. It necessarily changes the full arithmetic table, in which $M_c$ is central while $U$ is conjugate to $U^3\ne U$.

## 1. A bound on exceptional values

In one integral basis the shear takes $v$ to $v+2f$ and fixes $f,r$. The basis change multiplying $f$ by $3$ and fixing $v,r$ gives an operator $L$ with $LUL^{-1}=U^3$. Both changes are the identity modulo two. In a product at depth $N$, a surviving term changes fewer than $N$ slots, a vanishing score strip at $m=2N^4$. Thus both operators preserve $D$. The [polynomial estimate](../gaussian-shear-rank/README.md) makes every nonzero polynomial in $U$ invertible in the limit. For this proof only the field $\mathbb Q(U)$ is needed. All its nonzero elements preserve $D$ and every graph of $M_c$, since they commute with ordinary scalars. The ordinary field $\mathbb Q_2$ also preserves $D$.

For a finite expression $P(t)$ with old parameters let $R(t)$ be its rank. If it uses the graph of $t$ a total of $h$ times, there is a number $g$ for which
$$
 \sum_{a\in F}|R(a)-g|\le 2h                                    \tag{2}
$$
for every finite set $F$ in either acting field. The notation $R(a)$ uses the actual operator in that field. The number $g$ is common to both fields because it is the limit along **any** sequence of distinct rationals. The sharper bound $h$ in [Specialization](SPECIALIZATION.md) is optional here.

Here is the argument for (2). Introduce variables for every witness, write all equations as a pencil $P_0+tP_1$ on a product of old subspaces, and project solutions by $B$. Only $h$ unary equations depend on $t$. The output rank is the difference between the image ranks of the pencil with $B$ appended and the pencil alone. In either case $r(P_1)\le h$.

For either pencil, multiply a polynomial input of degree below $k=|F|$ by the pencil. The resulting coefficient map has rank at least $k$ times the supremum of the pointwise image ranks. Indeed, expanding around any one point gives a triangular matrix with that evaluation on its diagonal. Evaluating instead at the $k$ distinct points gives the sum of the pointwise ranks by interpolation. Evaluation loses at most $h$ in rank, since an output vanishing at all $k$ points is determined by its leading coefficient, in the image of $P_1$. Thus the sum of the deficits from the supremum is at most $h$ for each pencil. Subtracting proves (2).

Now $U,U^3,U^9,\ldots$ are distinct with identical test ranks by conjugation. Hence $R(U)=g$. Crucially, this conclusion still holds **with any ordinary scalar graph added as a parameter**, since $L$ commutes with all ordinary scalars.

## 2. The square of rational tests

For each old one-variable expression, at most countably many ordinary $c$ have $R(M_c)\ne g$, by (2). It suffices to take a countable list of expressions. Rational weights and thresholds are dense by the Gaussian strip estimate, the zero score being handled separately. All operations are continuous in rank distance. Thus outside one countable set we have $R(M_c)=R(U)$ for all old one-variable expressions. Fix such a $c$ and write $C=M_c$.

Consider any old two-variable expression of rank $R(s,t)$ using its two graphs $h_1,h_2$ times. Let $F$ be any set of $k>0$ distinct rationals and put
$$
                    A_F=k^{-2}\sum_{a,b\in F} R(a,b).
$$
Replace $U$ in $R(U,C)$ by $a\in F$ and average. The error is at most $2h_1/k$ by the last paragraph of Section 1. For each rational $a$, the second test is old in its parameters. Therefore $R(a,C)=R(a,U)$, and replacing $C$ by $b\in F$ and averaging costs at most $2h_2/k$. Starting instead from $R(C,U)$ in the opposite order gives the **same square**. Consequently
$$
   |R(U,C)-A_F|,\ |R(C,U)-A_F|\le 2(h_1+h_2)/k .
$$
Let $k$ grow. The two joint ranks are equal. Applying this to intersections as well gives equality of all distances. Swapping the two graph symbols now defines an isometric involution of the generated ranked diagram, extending to the completion and fixing $D$ pointwise. This argument does not interchange two unjustified iterated limits.

## 3. From equal ranks to an actual involution

The [lifting argument](CONJUGACY.md#1-lifting-a-whole-table-isomorphism-to-vectors) is essential. Here is why it applies to the original vectors. They are functions $M_n^n\to M_n$ modulo negligible normalized log image. For every nonzero unary label $K$, choose continuum many readouts $v_\alpha$ in $K$ by using a growing prefix of each infinite binary string to select an input coordinate, then mapping it onto the stage submodule $K_n$. Any fixed finite list of distinct strings eventually uses distinct coordinates. Its tuple belongs to a label precisely when that label contains the whole product $K^s$, because it enumerates that product at the stages.

Match vectors one at a time, preserving and reflecting membership of tuples under the diagram isomorphism. Given a partial match of size less than continuum, the positive conditions on a new vector have simultaneous solutions $y_0+K$ in the target by projection and [coset compactness](COMPLETE.md#1-two-forms-of-completeness). The reverse projection argument rules out a negative condition excluding this entire coset. If $K=0$ we are done. Otherwise try $y_0+v_\alpha$.

For one fixed parameter tuple of length $p$, take any finite list of distinct rejected indices, each with a violated nonmembership test $Q_i$. Its vertical direction $V_i$ misses positive rank in $K$. The relation
$$
 \exists\,a\in W^p,\ b\in W\qquad (a,b+t_i)\in Q_i\quad\text{for every }i
$$
holds for the selected readouts, hence for all $(t_i)\in K^s$. Projection first onto the $t_i$ and then onto $(a,b)$ bounds
$$
                   \sum_i [r(K)-r(K\cap V_i)]\le p+1.
$$
Only countably many indices can therefore be rejected for each parameter tuple. Fewer than continuum many tuples leave a choice. Alternating the two directions gives a rational linear bijection implementing the exchange. Linearity follows from matching the rational graph tests.

For order two, split each function domain in half. Both halves still have enough independent input coordinates, and membership on their direct sum is componentwise. If $g$ implements the exchange on one half, then $J(x,y)=(g^{-1}y,gx)$ works on the two halves. Run this construction once on one frame component and repeat identically on the other relabeled components [as in the frame argument](CONJUGACY.md#5-keeping-the-actual-relabelings). This proves (1).

## Exactly which ordinary numbers are exceptions?

The proof above needs no classification of the old center. The [coefficient and conjugacy theorems](CONJUGACY.md#2-the-orbit-calculation) identify the exceptional set exactly as the elements of $\mathbb Q_2$ algebraic over the old coefficient field $B$. In particular the exceptional set does not depend on a choice of dense list. The open question whether $B=\mathbb Q$ does not enter the exchange proof.
