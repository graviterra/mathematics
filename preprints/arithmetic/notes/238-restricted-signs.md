# Which collections of searches can expose a sign?

Research derivation • 15 December 2026

The question is about the **whole space** of possible square products in the supplied list. A basis vector involving nine discriminants would give only an upper bound on how many are needed. Here is how the lower bound was checked.

## A linear sign on a kernel

Let the columns be positive units $q_i$ with known $x_i^2\equiv q_i\bmod N$. Form the prime valuation parity matrix $V$ or any exact representation of its binary kernel by the procedure of [note 214](214-square-kernel.md). For $v\in\ker V$ put
$$
 z(v)=\frac{\prod_{v_i=1}x_i}{\sqrt{\prod_{v_i=1}q_i}}\pmod N ,
$$
using the positive integer root. Then $z(v)^2=1$. On symmetric difference of subsets the common numerator factors removed are $x_i^2$, which equal the removed denominator factors $q_i$ modulo $N$. Thus $z$ is multiplicative under addition in the kernel.

For odd $N$ this gives a binary sign at each maximal prime power. Modulo simultaneous reversal of all signs we get a linear map to a vector space of dimension one less than the number of distinct prime divisors. On a product of two distinct odd primes the single bit
$$
      s(v)=[1<\gcd(z(v)-1,N)<N]
$$
is therefore linear. In general a single nontriviality bit need not be linear. For several factors, use separate relative signs across the finest partition produced by the basis, as in [note 214](214-square-kernel.md). All prime powers grouped in one final block agree on every basis vector and hence on the kernel. For this step one may compare signs modulo these blocks without knowing their prime factors.

## Simultaneous restriction

Order the columns and reduce by increasing column index. Track a formal combination for each pivot. Every dependent column $j$ gives a kernel vector $v_j$ with a unique dependent index $j$ and the remaining entries at independent columns. These vectors are a basis. Evaluate $s$ on each, then set $\lambda_j=s(v_j)$ at dependent columns and zero at all other positions. This extends the sign to a linear functional on all columns. In particular $s(v)=\lambda v$ on the kernel.

For a set $S$ of permitted columns the following are equivalent.
* Some square product supported on $S$ separates the two prime factors.
* The row $\lambda_S$ is outside the row space of $V_S$.
* Appending $\lambda_S$ increases the binary rank of $V_S$ by one.

Indeed the kernel on a restriction embeds by extending with zeros. Its annihilator is the row space. Changing the extension of the sign by any row-space element has no effect. All private-prime deletions made on the entire list preserve the restricted kernels, since a dependence on a smaller list already extends to the entire list. This also permits using a common gcd basis on every restriction.

Equivalently, write the independent kernel vectors as columns of $K$ and the vector of their signs as $y$. The permitted coefficients $u$ satisfy $K_{\bar S}u=0$. They give a split exactly when $yu=1$. Hence a split exists on $S$ exactly when $y$ is outside the row space of $K_{\bar S}$. This version is useful when the full kernel is small.

We group the columns by auxiliary prime and call a group subset productive if this rank increases for its union of columns. The first productive cardinality is the minimum number of distinct auxiliary primes required in that list. **Finding some split** uses linear algebra and one basis. **Proving the smallest possible support** by scanning subsets may take exponential time in the number of groups. The tests in [note 239](239-pooling.md) and [note 240](240-companions.md) were capped at twelve groups. [Note 244](244-support-size.md) explains why a universal solver should avoid imposing a short support requirement.

## Where the arithmetic enters

An ordinary parity dependence can give the same sign everywhere. That is why the sign row is needed. [Note 241](241-carry.md) independently computes an extension with local character values and checks the ranks. [Note 242](242-public-signs.md) gives calculations from public data and the limits of the ordinary Jacobi character. The linear tests do not themselves generate the collection of useful columns.
