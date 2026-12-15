# From arbitrary factorization to one parity calculation

Research note • 14 December 2026

The middle window in [note 10](10-middle-window.md) exposed two simplifications. The hard semiprime instances can use only one valuation level, and they only need binary information. Here we replace the unknown factors by a structured parity calculation. A separate argument covers all multiplicities and any number of distinct primes.

## A precise target

A binary subcube $X(f,h)$ is the set of integers $h+u$ with $u$ ranging over every submask of $f$. The masks have no common one-bit. Take $h$ odd, $f$ even and both less than $2^k$. Thus all members are odd. Call the members of two such sets $x,y$. Let $r$ be a power of two, including 1.

For an odd $n<2^k$ we ask for the single bit

$$
 P_k(X,Y,r;n)
  =\#\{(x,y)\in X\times Y:xy^r\equiv n\pmod{2^k}\}\pmod2 .
$$

In this note and the two that follow, a parity of 1 means an **odd number of witnesses**. It need not have the same truth value as the binomial decision.

**Theorem.** A deterministic algorithm for $P_k$ using polynomial time in $k$, even just for $r\le k$ and subcubes formed from intervals with fixed high bits and free low bits other than bit zero, would factor every positive integer in deterministic polynomial time. This would solve the original decision problem by [the digit formula](01-signatures.md). The reduction does not need a conjecture about primes, a random isolation step, or a restriction on their multiplicities.

[Note 13](13-cancellation.md) proves an exact cancellation law for $P_k$. [Note 14](14-short-series.md) computes it in a parameterized range. That range does not yet cover the theorem.

## 1. Make congruence mean equality

Work with an odd input $N>1$ and $k=\operatorname{bitlength}(N)$. Strip powers of two first on general input. We want parity of the solutions $xy^r=N$ with $3\le y\le U$ odd. In a given range

$$
     2^j\le y^r < 2^{j+1},
$$

require $1\le x\le\lfloor N/2^j\rfloor$, $x$ odd. This preserves all exact solutions. Every candidate product is positive and strictly below $2N$. Since $N<2^k$, its only possible value congruent to $N$ is $N$ itself.

The interval for $y$ at each $j$ is computed by exact integer roots. There are at most $k$ ranges. Each odd interval can be partitioned into $O(k)$ subcubes by decomposing the consecutive integers $(y-1)/2$ into aligned intervals of length a power of two. At each length at most two maximal aligned intervals are needed. The same applies to $x$. Thus $O(k^3)$ rectangular queries suffice for each $r$.

A rectangle with odd parity contains a solution. Split its $y$ interval into two subcubes by fixing the highest free bit. Exactly one half has odd parity. Query one child and repeat until $y$ is known. Since $x$ is determined for fixed $y$, this identifies a true divisor, which can also be verified directly.

## 2. Force an odd count even with repeated primes

Suppose $N=\prod p_i^{e_i}$. The exponents are used only in this proof. For each $r=2^t$ with $2\le r\le k$ take $U=\lfloor N^{1/r}\rfloor$. The number of eligible $y>1$ with $y^r\mid N$ is

$$
              \prod_i(1+\lfloor e_i/r\rfloor)-1 .
$$

In particular its parity equals 1 exactly when some $e_i$ has a one at binary position $t$, counting the units bit as position 0. If $e_{\max}\ge2$, the largest power of two at most $e_{\max}$ works. Any solution is proper since $r\ge2$.

If no such rectangle has odd parity then $N$ is squarefree. Take $r=1$ and $U=\lfloor\sqrt N\rfloor$. For a squarefree composite with $s\ge2$ prime divisors there are $2^{s-1}-1$ eligible $y$, an odd number. This follows by counting each complementary pair once and removing $(1,N)$. A prime has no eligible pair. Hence if all rectangles are even at every stage, the input must be prime.

One can stop at the first odd rectangle in any valid stage, without first computing the aggregate parity of a stage. A proper factor suffices regardless of the parity elsewhere. Recursing on the factor and its quotient gives at most $2k-1$ nodes since every prime is at least two. Multiplicities in the output are retained. This proves the theorem.

**Example.** The proper divisors of 45 are $3,5,9,15$. Their bitwise XOR is zero, and its two nontrivial unordered factor pairs cancel in parity. At $r=2$, only $y=3$ has $y^2\mid45$ among the eligible integers. At $N=3^4\cdot5$, the aggregate at $r=2$ is even, while $r=4$ again isolates 3. A test restricted to squares of divisors would miss this distinction.

## 3. Why characteristic two is useful

For $r=1$ a fully symmetric rectangle loses every off-diagonal pair. In the polynomial $\sum_{x,y\in X}Z^{xy}$ over the field with two elements, swapping $x,y$ cancels unequal terms, leaving just $\sum_x Z^{x^2}$. Section 2 makes the asymmetry deliberate.

There is also an exact graph description. For the moment allow arbitrary free and fixed binary positions on the two sides. Use $Z=1+t$ and expand

$$
 (1+t)^{xy}
  =\prod_{a,b}\big(1+x_a y_b t^{2^{a+b}}\big)
$$

over the field with two elements, where $x_a,y_b$ are bits. This follows from repeated squaring. Sum over all assignments of free bits. A monomial missing any free variable contributes zero because it occurs an even number of times. A positive power of each free variable contributes one. Fixed zeros delete edges, and fixed ones impose no coverage requirement. Thus the sum counts edge sets hitting every free vertex with edge weight $2^{a+b}$ added to the exponent of $t$.

A direct expansion of that graph can be enormous. The next note evaluates its first nonzero weight, including cancellations between different edge sets of equal weight, from the two masks alone. For $r>1$ we work directly with multiplication of odd residues.

## 4. Verification and remaining cost

The exact series method of [note 14](14-short-series.md), allowed to run through its full required precision, was used for $P_k$ on every odd $3\le N<1024$. The search used 14,676 rectangle decisions, including child queries. Every query was independently compared against direct pair enumeration. The factors matched trial division for all 511 inputs, including 340 composites. The resulting 23,551 decisions for all $1\le i\le j\le k$ agreed with explicit binomial products. There were 134 splits at powers greater than one and 381 ordinary splits across recursive calls.

[Counts by bit length](parity-bridge.csv) also record the largest required series length. At $k=10$ it reached 256. The table exposes why this is an exact experiment rather than a polynomial-time solution. The missing step is to compute deep coefficients without visiting all earlier ones.
