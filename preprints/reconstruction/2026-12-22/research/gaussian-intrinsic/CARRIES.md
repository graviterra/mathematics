# A high-digit test for irrational scalars

**Graviterra · Gaussian flags and reconstruction · Written proof**

Here is a second way to test an arithmetic scalar, using ordinary binary digits. It gives a necessary condition on the simultaneous sizes of matrices presenting the primitive cuts if the [coefficient field](DEPTH.md) contains an irrational number. It works in arbitrary dimension, also after taking any number of identical copies and changing the common basis.

Use $q=2^k$, $N=2k$, $R=\mathbb Z/q^2$ and $V=R^d$ in a chosen basis. In each coordinate let
$$
                     \tau(x)=\left\lfloor\frac{x\bmod q^2}{q}\right\rfloor
$$
with least nonnegative representatives. Apply $\tau$ in every coordinate of every tuple. For a submodule $P\subset V^m$ define
$$
              e(P)=\frac{\log_2|\{\tau(x)+P:x\in P\}|}{Nd}.
$$
The rank distance $\rho$ is normalized binary length of the sum modulo the intersection, with the same divisor $Nd$. We make **no** linearity assumption on $\tau$ at finite depth.

## 1. Every irrational scalar has infinitely many depths of maximal discrepancy

For $a\in\mathbb Z_2$ define the integral lattice
$$
       \mathcal L_k(a)=\{(r,s)\in\mathbb Z^2:s\equiv ar\bmod 2^{2k}\}.
$$
Let $h_k(a)$ be the shortest nonzero sup norm in the lattice. Then
$$
 \boxed{\quad a\notin\mathbb Q\quad\Longrightarrow\quad
                 h_k(a)\ge 2^k/3\ \text{for infinitely many } k.\quad}       \tag{1}
$$
Otherwise take a shortest vector for each sufficiently large consecutive $k$. The determinant of the vectors at $k,k+1$ is a multiple of $q^2$ and has absolute value below $4q^2/9$, so all these vectors lie on one rational line. Write them as $n_k(r,s)$ for a fixed primitive pair. Then $v_2(n_k)<k$ and $n_k(s-ar)$ is divisible by $2^{2k}$. Thus $s=ar$ in $\mathbb Z_2$, forcing $r\ne0$ and $a\in\mathbb Q$.

For a scalar graph $G_a$ the cost $e(G_a)$ is the normalized log size of the image of the commutator
$$
                         x\longmapsto \tau(ax)-a\tau(x).          \tag{2}
$$
At a depth in (1) each **one-coordinate** output of (2) has at most $81$ preimages. Indeed write
$$
              x=r+qu,\qquad ax\bmod q^2=s+qv,\qquad
                        0\le r,s,u,v<q .
$$
A fixed value of $v-au$ restricts $(u,v)$ to one translate of $\mathcal L_k(a)$. A square of side $q$ with its upper faces omitted contains at most nine points from such a translate, by partitioning it into nine half-open squares of side $q/3$. Once $(u,v)$ is chosen, the pair $(r,s)$ lies in one translate by the same congruence. This gives the claim. Independence of the $d$ coordinates now gives
$$
           e(G_a)\ \ge\ 1-\frac{\log_2 81}{N}
                            \qquad\text{at those depths}.          \tag{3}
$$
At other depths very good rational approximation can occur. The use of ordinary limits in this application matters.

## 2. The cost respects every construction

Per coordinate $\tau(x+y)-\tau(x)-\tau(y)$ has at most four values. They come from one carry across the midpoint and one wrap at $q^2$. Consequently
$$
             |e(P)-e(Q)|\le\rho(P,Q)+2m/N .                      \tag{4}
$$
To bound $e(P)$, write each element of $P$ as one of $|P/(P\cap Q)|$ representatives plus an element of $P\cap Q$. On the latter, $\tau$ has at most $2^{Nd e(Q)}$ values modulo $Q$, each giving at most $|Q/(P\cap Q)|$ values modulo $P$. Include the additive errors and interchange the modules.

For an integer matrix $M$ write $b_i$ for the sum of the absolute row entries in row $i$. For arbitrary vectors of residues, coordinate $i$ of $\tau(Mx)-M\tau(x)$ has at most $(2b_i+3)^2$ values. Indeed it is
$$
      \left\lfloor\frac{(Mr)_i}{q}\right\rfloor
                -q\left\lfloor\frac{(M(r+qu))_i}{q^2}\right\rfloor ,
          \qquad 0\le r_j,u_j<q.
$$
In particular a generating matrix $M$ of any width and height $md$ for $P$ gives
$$
                e(P)\le \frac{2}{Nd}\sum_{i=1}^{md}\log_2(2b_i+3).
                                                                        \tag{5}
$$
This proves $e(G_a)\to0$ for integral rational $a$ by using the column pair of a fixed odd denominator and its numerator. Together with (3) it gives an exact rationality criterion by a single operation on digits.

For sums the costs add up to $2m/N$ of additional error, by additivity with carries. For intersections the costs are at most additive, by the injection of the quotient by the intersection into the product of quotients. For the image by a fixed integer matrix on tuple slots, the old cost plus $O_M(1/N)$ bounds the new cost by the displayed carry calculation. The same bound holds for an inverse image, by mapping the quotient by the inverse image into the quotient by the target. These bounds are uniform in $d$. Fixed rational operations are represented by clearing denominators in the finite systems of equations. A fixed nonzero integer has a kernel and cokernel of normalized length $O(1/N)$ in each slot.

In particular, if a finite term $P$ has primitive occurrences $U_1,\ldots,U_h$, counted with repetition in the expression tree, then
$$
                 e(P)\le \sum_{i=1}^h e(U_i)+O_P(1/N).            \tag{6}
$$
The zero and full spaces have zero cost.

## 3. A quantitative obstruction in the Gaussian problem

At the equal-gap [dyadic model](DEPTH.md#1-dyadic-degrees-and-ordinary-limits), all fixed term distances to an ordinary arithmetic scalar have ordinary limits. For the additional scalar simply use its fixed primitive pair in the kernel argument there. This remains true in arbitrarily many identical copies, in any common basis. If $a$ is an integral irrational scalar and a fixed rational term satisfies
$$
                       \lim_N\rho(P,G_a)=1-\delta<1 ,
$$
then along **every sufficiently large depth of (1)**, in every such presentation, one must have
$$
                   \sum_{i=1}^h e(U_i)\ \ge\ \delta-o(1).         \tag{7}
$$
This follows from (3), (4) and (6). Each input may be replaced by another submodule at the additional expense of its rank distance and $O(1/N)$ by (4). In particular, if the new inputs have integer generating matrices with absolute row sums $b_{i,j}$, then
$$
             \sum_{i=1}^h\rho(U_i,U_i')+
                \frac{2}{Nd}\sum_{i,j}\log_2(2b_{i,j}+3)
                       \ \ge\ \delta-o(1).                         \tag{8}
$$

By the [finite witness theorem](GAP.md), if $B$ contains **any** irrational, one can take such a witness, after multiplying the scalar by a fixed power of two to make it integral. Conversely it suffices for $B=\mathbb Q$ that every finite list of primitive predicates admit, at all large even depths, common coordinates with the left side of (8) tending to zero. The choice of coordinates may depend on the list and depth, and the generating columns may be chosen separately. The same conclusion holds for any fixed list of [transfer tests](TRANSFERS.md) with ordinary limiting distances, using the corresponding node normalization.

This proves an obstruction, without assuming that small integer matrices exist. Direct expansion of a power of a sum can give row sums exponential in the polynomial degree. The degree is much larger than $N$ in the available Gaussian presentation. Thus (8) alone does not compute $B$.
