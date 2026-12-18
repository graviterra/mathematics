# The half-Cayley square depends on which reading stays fixed

[Three local flags and the small square](SQUARE.md) · Written proof

There are three canonical unipotent transports on the same triple of flags, up to reversing the moves. One fixes each flag and carries one remaining flag to the other. The half-Cayley construction makes the squared move cheap for **one** choice of fixed flag. For either of the other two choices the limiting lower bound on mean squared score displacement is **1/4**. Equal averaging over the three choices thus costs at least **1/6** in the limit. This bound concerns the squares of the canonical transports. It gives no universal lower bound for the seven-reading covariance defect.

## A finite inequality

Let the square of scores have side length N, with scale factor $a=\sqrt{12/(N^2-1)}$. Use the notation F, G, H = UF of the companion note. On a chain of length m, in order from index 0 to m−1, F uses prefixes, G uses suffixes, and G scores increase by a per step. Let V be the upper unitriangular matrix taking G to H. It fixes F. Its column j is the vector in the intersection of the first j+1 positions of F with the first m−j positions of H, normalized at index j. Existence and uniqueness follow from opposition of F and H. It can be computed by eliminating the columns of U starting at the bottom row.

For $K_m=\lfloor m/4\rfloor$, the direct sum over chains satisfies

$$
d^2(G,V^2G) \ge
\frac{12}{N^2(N^2-1)}
\sum_{\substack{2\le m\le N\\m\ \mathrm{even}}}
(2-\mathbf 1_{m=N})\,
8\sum_{k=1}^{\lfloor K_m/2\rfloor}(2K_m-4k+1)^2.
$$

The right side tends to 1/4. Indeed the summand without multiplicity is $m^3/12+O(m^2)$, and the sum of even cubes with the displayed multiplicity is $N^4/4+O(N^3)$.

Let D be the alternating diagonal of the companion note. The upper unitriangular transport W from G to $U^{-1}F$ is DVD, since $DUD=U^{-1}$ and D fixes both coordinate flags. Hence $d^2(G,W^2G)=d^2(G,V^2G)$. Conjugating W by U gives the third transport. It fixes H and sends G to F, with the same square displacement since U fixes G. Reversing any of the three transports preserves the square displacement by invariance of the metric under simultaneous changes of basis.

## A triangular block from positive moments

Take an even chain $m=2n$ and write $K=\lfloor n/2\rfloor$. We may assume $K\ge 2$. Identify positions with coefficients of t modulo $t^{2n}$. The operator U multiplies by $(1+t)/\sqrt{1-t^2}$. For $0\le c<K$ take the even column $j=2(n-1-c)$ of V. Its allowed input to U is any polynomial of degree at most $2c+1$. Restrict to inputs $(1-t)p(t^2)$ with $\deg p\le c$. The output is $\sqrt{1-t^2}p(t^2)$ and has no odd coefficients.

Write $\mu_k=-[z^k]\sqrt{1-z}$ for $k\ge 1$. The binomial series, or the beta integral, gives

$$
\mu_k=\frac1\pi\int_0^1 x^{k-3/2}(1-x)^{1/2}\,dx.
$$

Read off the highest K even coefficients in reverse order. Up to overall sign the matrix sending the monomial coefficients of p to these coefficients is

$$
M_{r,b}=\mu_{n-1-r-b},\qquad 0\le r,b<K.
$$

The least moment index used is $n+1-2K\ge 1$. Every contiguous square block in the first q columns and rows $i,\ldots,i+q-1$ is positive definite. Its quadratic form is the integral of the square of a polynomial in $1/x$ against $x^{n-5/2-i}\sqrt{1-x}\,dx/\pi$.

In particular one can choose p uniquely to annihilate the first c reversed entries and normalize entry c to 1. The resulting vector meets the defining conditions of column j of V, so it is that column. In these reversed coordinates the indicated K-by-K block of V is the unit lower triangular factor L of M. Indeed the column operations multiply M on the right by an invertible upper triangular matrix, producing L. The earlier positive leading minors show that the upper triangular factor of M has positive diagonal. It follows that every minor of L on q consecutive rows and the first q columns is positive.

Now take column $j=2(n-1-c)+1$. Its input is $p(t^2)+tq(t^2)$ with $\deg p\le c$ and $\deg q<c$. The odd part of its output is $t(p(t^2)+q(t^2))/\sqrt{1-t^2}$. The odd positions above j must vanish and position j must be 1. These conditions uniquely determine $p+q$ by exactly the same elimination, now on the matrix

$$
M'_{r,b}=\nu_{n-1-r-b},\qquad
\nu_k=[z^k](1-z)^{-1/2}
=\frac1\pi\int_0^1 x^{k-1/2}(1-x)^{-1/2}\,dx.
$$

Again the consecutive-row minors in the first q columns are positive. The corresponding unit lower factor is denoted by L′.

Discard coordinates of index below $m-2K$, an invariant prefix since V is upper triangular. In the quotient the even axes are invariant by the zero odd coefficients in even columns. In order of decreasing index within each parity the two diagonal blocks are L and L′. Restriction to this quotient and the two diagonal blocks commutes with squaring and inversion.

## Why squaring cannot cancel the block

All minors of L are nonnegative. Here is an elementary elimination proof. For each column b in increasing order, eliminate entries below its diagonal by subtracting a multiple of the preceding row, working upwards from the bottom. Before eliminating column b, row i for $i\ge b$ is the original row i plus a combination of original rows $i-b,\ldots,i-1$, annihilating the first b columns. Its entry in column b equals the determinant on rows $i-b,\ldots,i$ and the first b+1 columns divided by the determinant on rows $i-b,\ldots,i-1$ and the first b columns. The empty determinant is 1. Both determinants are positive. The row description follows by induction since the preceding row has yet to change in this pass. Thus the multipliers are positive. Reversing the steps writes L as a product of identity matrices with one positive subdiagonal entry added. Their minors are nonnegative, so Cauchy–Binet proves the claim.

For every k, the minor of $L^2$ in the last k rows and first k columns is strictly positive. In Cauchy–Binet all terms are nonnegative and the term on the first k intermediate positions is positive. The corresponding minor of $L^{-2}$ is nonzero by the complementary-minor identity, since its complement after transposition is the southwest minor of size K−k of $L^2$.

All of this holds for L′ as well. Return to ordinary increasing index order. In the highest 2K positions, the minor on the first 2k rows and last 2k columns of $V^2$ or $V^{-2}$ is nonzero. Indeed sorting the rows and columns by parity exhibits a block triangular matrix with the two nonzero k-row minors on the diagonal.

## The opposite end of the chain

Let J reverse the positions, and write $B^\#=J B^{-\mathsf T}J$. On flags let the b-dimensional step of the dual flag be J applied to the annihilator of the original step of dimension m−b. This fixes F and G and intertwines B with $B^\#$. Since U is triangular Toeplitz, $U^\#=U^{-1}$. Thus $V^\#$ is upper unitriangular and takes G to $U^{-1}F$, so by uniqueness $V^\#=W=DVD$.

Taking the transpose followed by reversal sends the nonzero high-position minors of $V^{-2}$ to nonzero low-position minors of $V^2$, with only sign changes from D. The same applies with the two powers exchanged. Thus on **each** of the highest and lowest 2K positions, both powers have nonzero minors in the first 2k rows and last 2k columns.

## Counting displaced readings

For $1\le k\le\lfloor K/2\rfloor$, the high-position minor uses input indices at least $m-2k$ and output indices at most $m-2K+2k-1$. Projecting the transformed suffix onto this prefix has rank at least 2k. In a common splitting of the two flags this counts at least 2k pairs displaced downward by at least $2K-4k+1$ index steps, even after clipping both indices to the interval $[m-2K,m-1]$. Applying the inverse statement exchanges the flags and gives at least 2k pairs displaced upward by the same amount. The low-position minors give the same result for indices clipped to $[0,2K-1]$.

For any pair of indices, the absolute changes after clipping to these two disjoint intervals sum to at most the original absolute change. Hence the squared changes on the two intervals can be added as a lower bound, even for a pair counted in both. Order the displaced pairs separately in each sign and interval. Pairs numbered 2k−1 and 2k contribute at least $(2K-4k+1)^2$ each. Summing over two signs and two intervals bounds the sum of squared index changes on this chain from below by

$$
8\sum_{k=1}^{\lfloor K/2\rfloor}(2K-4k+1)^2.
$$

The two-flag intersection counts add over chains, including where scores coincide. Summing over the even chains, multiplying by the squared score step and dividing by the number of positions gives the finite inequality. Odd chains need no estimate.
