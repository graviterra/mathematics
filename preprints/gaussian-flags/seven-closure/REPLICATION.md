# Replication on finite binary linear supports

**Written extension.** One choice of slot weights and digit depths gives the replication identity (O7) together with the signed frame laws and matrix independence for the binary linear system. The supports are finite coordinate blocks in a countable family of binary coordinates. Relabellings are finite-coordinate invertible binary linear maps. This result concerns linear partitions and linear relabellings only.

The weight argument is the harmonic construction in [Replication for finite flags](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/REPLICATION.md). We give the comparison using composition lengths, including how the relabellings can be synchronized for a whole matrix.

## 1. The replication assertion

Use the binary reading space with coordinate basis $e_i$. A weighted chain on a finite block $I$ assigns real weights to an adapted basis of the coordinate span $H_I$, with zero weights on the complementary coordinate block. Its upper-weight spans define the chain. The sum on disjoint blocks is the direct sum of weighted chains. For negative thresholds the zero-weight directions are part of the surviving span. Equivalently, after splitting into disjoint blocks, the score of the sum is the sum of the block scores.

Take pairwise disjoint finite blocks $I_j$, positive integers $q_j$, and blocks $I'_{jk}$, $1\le k\le q_j$, pairwise disjoint across all $(j,k)$. For each copy let a linear relabelling $g_{jk}$ send $H_{I_j}$ onto $H_{I'_{jk}}$ and its coordinate complement onto the corresponding coordinate complement. The two families of blocks may overlap each other. The complement condition keeps both signs on the stated support. Fix a rational matrix with columns $v_i$, real thresholds $a_i$ and chains $x_{ij}$ on $I_j$. Write
$$
       x_i=\sum_j x_{ij},\qquad
       x'_i=\sum_j q_j^{-1/2}\sum_{k=1}^{q_j}g_{jk}x_{ij}.
$$
We claim that the limiting cuts satisfy
$$
  r\left(\sum_i v_i F(x_i)^{a_i}\right)
   =r\left(\sum_i v_i F(x'_i)^{a_i}\right).
$$
Here the product by a column means the image of a single cut under that column. Every column uses the same replication datum, with its own choices of chains and threshold.

## 2. Weights and depth

Put $H_m=\sum_{s=1}^m1/s$ and $w_s=(s H_m)^{-1/2}$ for $1\le s\le m$, extending by zero. In the exterior model over $\mathbb Z/2^N\mathbb Z$ replace $1/\sqrt m$ in slot $s$ by $w_s$. Then $\sum_s w_s^2=1$ and $\max_s w_s=H_m^{-1/2}\to0$. Require
$$
                   N\to\infty,\qquad N/\sqrt{H_m}\to0 .
$$
For the [simultaneous depth selection](DEPTH.md), replace its candidate depths by $2^n,2^{n+1},\ldots,2^{2n}$ at stage $n$. Take $m=m(n)$ with $H_m\ge n^2 2^{4n}$. Use the same minimizing rule for the first $n+1$ tests. The weighted primitive cuts in any lifted basis remain free coordinate spans with membership sets independent of the depth. This proves the two required limits. Work with the first $n$ binary coordinates at stage $n$. Every fixed list of supports and transformations eventually fits.

The [lift comparison](DIGITS.md) holds with strip width
$$
                   2(N-1)\max_s w_s\sum_\ell |b_\ell|
$$
for a fixed weight list $(b_\ell)$ on a fixed finite block, because fewer than $N$ slots can change. Any unused coordinates carry zero weights. The limiting Gaussian argument follows from the triangular-array central limit theorem. For a given linear combination of the inclusion scores, the unweighted slot variables are independent copies of a centered bounded variable with variance $\sum_\ell b_\ell^2$. The largest weighted summand tends uniformly to zero, so the Lindeberg condition holds. A zero-variance combination is identically zero, with its literal constant cut. Consequently all the previous frame, lift and approximation arguments apply with these weights.

## 3. A single comparison space for every column

Fix the finite replication datum. On the original side order the disjoint blocks and choose lifts in each block, giving the one-slot factorization into exterior algebras of the blocks and the remaining coordinates. On the copy side use the same block order with the copies grouped by $j$. Lift each binary isomorphism $g_{jk}|_{H_{I_j}}$ once to a module isomorphism onto the corresponding copy by lifting a matrix with odd determinant. Use it on **every** column for that copy. Compatible lifted bases of individual chains may be chosen separately for each column. The lift comparison shows that their use changes the limiting ranks by zero. The module identifications themselves are independent of the column.

Reorder tensor factors, dropping unrestricted factors and adjoining them when necessary. Tensoring by an unrestricted free module multiplies lengths and ambient rank by the same factor, preserving normalized lengths of all column sums. These operations therefore give the same comparison space on each side,
$$
                  \bigotimes_j E_j^{\otimes q_j m},
      \qquad E_j=\bigwedge (\mathbb Z/2^N\mathbb Z)^{|I_j|}.
$$
The unused $q_jm-m$ slots on the original side have weight zero. On the copy side group the $q_j$ slots having the same index $s$ consecutively. Exterior block order is fixed before the tensor reordering. Any exterior sign incurred in expressing a basis monomial in that order is a unit and does not affect the corresponding spans.

For the original cut the coefficient sequence on block $j$ is $w$, padded by zeros. For its copy it is $D_{q_j}w$ with
$$
               (D_qw)_s=q^{-1/2}w_{\lceil s/q\rceil},
               \qquad 1\le s\le qm .
$$
Both sequences have squared norm one. On $s\le m$, $(D_qw)_s\le w_s$, so
$$
       \langle w,D_qw\rangle
       \ge\sum_{s\le m}(D_qw)_s^2
       \ge H_{\lfloor m/q\rfloor}/H_m \longrightarrow1
$$
for each fixed $q$. Hence $\|w-D_qw\|_2\to0$.

## 4. Passing from single cuts to matrix ranks

Fix a column $i$. In its own adapted basis on each block write $Z_{ijs}$ for the centered one-slot score on the uniform exterior monomial in slot $s$. These variables are independent over $(j,s)$, with variance $\sigma_{ij}^2$ equal to the sum of squared chain weights in that block. Both cuts are coordinate spans in the same basis for this column. Their scores $Y_i,Y'_i$ therefore satisfy
$$
   \mathbb E (Y_i-Y'_i)^2
    =\sum_j \sigma_{ij}^2\|w-D_{q_j}w\|_2^2\longrightarrow0 .
$$
The normalized symmetric length distance between the two cuts equals the probability of differing threshold decisions. It is bounded by
$$
       \Pr(|Y_i-a_i|\le\varepsilon)
       +\varepsilon^{-2}\mathbb E(Y_i-Y'_i)^2 .
$$
If $\sum_j\sigma_{ij}^2>0$, take the limit superior and then let $\varepsilon$ decrease to zero by continuity of the limiting Gaussian law. If the variance is zero, the two cuts agree exactly.

This calculation did not require simultaneous splitting of different columns. In the common space the symmetric length distance between the two sums of column images is at most the sum of the individual cut distances by contraction under matrix images and addition. Interpret the fixed rational columns by clearing their denominators in the finite modules. The bound tends to zero and passing to the rational rank realization gives the displayed identity. The same argument works for every fixed matrix term in the compared cuts, since every such term uses only finitely many operations.

## 5. One space for the finite supports

At stage $n$ take the regular direct sum over $\mathrm{GL}_n(\mathbb F_2)$ with inverse relabelling in each summand as in [the seven-point model](SEVEN.md#3-realize-the-group-and-the-space). Use trivial actions and zero-weight data until a fixed support fits. For every fixed finite-coordinate transformation the representation identities hold at all sufficiently late stages. They are exact on the [function-space quotient](REALIZATION.md). The lift comparison is uniform over all the summands, even as their number grows. For each relabelling use one invertible lift on the entire expression, followed by the lift comparison for each input. Appending zero weights preserves the strip widths and the distributions of the weighted scores. Consequently every fixed expression has the same limiting rank as the unrelabeled one, uniformly over summands. This justifies averaging both the replication and the disjoint-block identities. The rank arguments apply to weighted binary linear chains with their chosen complementary supports. They make no assertion for arbitrary permutations of an alphabet of outcomes.
