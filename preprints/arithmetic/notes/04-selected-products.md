# Selected products without expanding the coefficients

This note treats the larger family that led to the two-index question. For odd $N$, write $b=\operatorname{bitlength}(N)$, $M=2^b$ and $C_j=\binom{2^j}{2^{j-1}}$. For a subset $I$ of $\{1,\ldots,b\}$ and a multiplier $w\in\{1,b\}$ ask whether

$$
 N\mid\left(\prod_{j\in I} C_j\right)^w.
$$

The number of omitted positions is $k=b-|I|$. For distinct $i,j$, the main problem corresponds to $w=1$, $k=b-2$. Equal indices are handled with one position and multiplier two.

## Exact enumeration over the omitted positions

Let $J=\sum_{j\in I}2^{b-j}$ and $K=M-1-J$. A submask of $K$ is a word that can have ones only where $K$ has ones.

If the answer is negative, some prime $p$ with exact exponent $e$ in $N$ receives fewer than $e$ contributions including multiplicity. Thus at least one $h\in[1,e]$ has no selected contribution. For $u=p^h$ the [local digit formula](01-signatures.md) forces

$$
 d=\lfloor M/u\rfloor>0,\quad d\mathbin{\&}J=0,\quad
 \left\lceil Nd/M\right\rceil=N/u.
$$

The last equality uses $u\mid N$ and $N<M$. Iterate through the nonzero submasks $d$ of $K$. Let $t=\lceil Nd/M\rceil$. Skip if $t$ does not divide $N$ or $N/t$ is not a prime power. For each resulting base prime $p$ compute

$$
 v=w\sum_{h\ge1}\operatorname{popcount}
      \big(\lfloor M/p^h\rfloor\mathbin{\&}J\big).
$$

Reject exactly when $v<\nu_p(N)$ for one of these candidates. Checking that $d=\lfloor M/(N/t)\rfloor$ is an optional additional filter. The exact valuation is needed because another level can make up for a missing contribution.

The running time is $O(2^k\operatorname{poly}(b))$ with polynomial space. Prime-power detection by exact integer roots followed by [deterministic primality testing](https://doi.org/10.4007/annals.2004.160.781) is polynomial. See the [published erratum](https://annals.math.princeton.edu/2019/189-1/p06). The small reference checks used trial division, which is sufficient for checking them but does not supply that complexity bound.

## Two-list acceleration

The following bound concerns deterministic bit complexity. Keep $M$ and $J$ fixed while recursing on odd divisors $n\mid N$. At a prime power decide by the digit formula. Otherwise use the nonzero submask witness above with $n$ in place of $N$. The same proof works since $n<M$.

Divide the free positions into two lists of sizes at most $\lceil k/2\rceil$ and enumerate the respective partial submasks $u,v$. For $u+v>0$,

$$
 \lceil n(u+v)/M\rceil
 =\lfloor nu/M\rfloor+\lfloor nv/M\rfloor+c,\qquad c\in\{1,2\}.
$$

It cannot be zero increment because $n$ is odd and $0<u+v<M$. Extra sums from trying both increments are harmless if they are used only to find verified factors. A hit alone must never be interpreted as the decision bit.

Write $n=a^s$ with $s$ maximal. If $a$ is prime the local calculation applies. Otherwise search for a pair sum $t$ with $\gcd(t,n)$ not a power of $a$, counting 1 as $a^0$. A missing witness supplies $t=n/p^h$ of precisely this kind since it reduces the exponent of just one prime in a number with at least two distinct prime factors.

### How to implement the search

For each carry $c$ form the list of integers $X=\lfloor nu/M\rfloor$ and $Y=-\lfloor nv/M\rfloor-c$. For each $l=0,\ldots,s-1$, group both lists by their ordinary residue modulo $a^l$. Within the same group compare the next digits

$$
 U=\lfloor X/a^l\rfloor\bmod a,\qquad V=\lfloor Y/a^l\rfloor\bmod a.
$$

Deduplicate the right digits. Seek any pair with $1<\gcd(U-V,a)<a$. Such a pair exists for a sum $t=X-Y$ with non-power gcd by taking $l$ maximal such that $a^l\mid t$. Conversely, any pair found gives a proper factor of $a$.

Build $P(Z)=\prod_V(Z-V)$ in each group over $\mathbb Z/a\mathbb Z$. Evaluate $P$ and its derivative at all left digits. When $U$ is in the right list, use $P'(U)$ to remove the one equal term. Otherwise use $P(U)$. A nonunit product proves at least one nonzero difference has a nontrivial gcd. Scan just that one row to find it. Deduplication and the derivative are necessary because an identical residue does not split $a$.

[Fast multipoint evaluation](https://fredrikj.net/fdoc/html/algorithms/polynomials/subproduct-tree.html) uses monic remainders, which work over the composite coefficient ring. Product trees and fast polynomial multiplication give total $\widetilde O(2^{k/2}\operatorname{poly}(b))$ bit work across the groups and layers. [Costa and Harvey](https://www.ams.org/mcom/2014-83-285/S0025-5718-2013-02707-X/S0025-5718-2013-02707-X.pdf) give related algorithmic background. The reference check used direct polynomial arithmetic instead of timing fast multiplication.

### Coprime recursion

Suppose a proper factor $g$ of $a$ is found. Since $a$ is not a perfect power, the ratios $\nu_p(g)/\nu_p(a)$ are not all equal. Otherwise a common nonintegral ratio would force a common divisor of all exponents of $a$. For $1\le u,v\le b$ try

$$
 f=\gcd\left(a,\left(\frac{a^u}{\gcd(a^u,g^v)}\right)^b\right).
$$

This selects the entire prime-power components of $a$ with ratio strictly below $u/v$. Using the maximum ratio as threshold works, so some choice yields $1<f<a$. Recurse on $f^s$ and $(a/f)^s$. They are coprime, and the total number of recursion nodes is $O(b)$. If no separating pair exists at any layer, the missing-witness implication proves divisibility for the node.

For $k=O(\log b)$ this gives polynomial time. For the requested pair of coefficients $k$ can be $b-2$. This algorithm does not then yield polynomial time.

## A large, deliberately structured check

Take $N=(2^{1279}-1)(2^{769}-1)$, of bit length 2048. Omit the positions

$$
 109,310,513,702,803,913,1147,\ \boxed{1278},\ 1400,1511,1613,2000.
$$

The 4,095 nonempty submasks gave no $t\mid N$ satisfying the consistency filter. The product is zero modulo $N$. Replacing 1278 by 1279 gave one consistent candidate $p=2^{1279}-1$. Its first contribution has only digit 1279 set and $p^2>M$, so this product is nonzero even when raised to $b$. The base prime was checked by Lucas–Lehmer and is listed by [GIMPS](https://www.mersenne.org/primes/). No assertion about generic cryptographic instances follows from these structured examples.
