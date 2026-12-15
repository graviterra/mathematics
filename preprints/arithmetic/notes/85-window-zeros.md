# Deterministic recovery from the zeros of short binomial averages

Research derivation • 14 December 2026

The following problem uses only a zero test. For a positive modulus $M$, a small prime $\ell$ and $1\le k<\ell$, return
$$
        \left[\sum_{x=0}^{M-1}\gcd\left(M,\binom{x}{k}\right)
                                                   =0\bmod\ell\right].  \tag{1}
$$
We require $\ell$ smaller than every prime factor of $M$. Thus $k!$ is a unit modulo $M$. By [note 84](84-binomial-windows.md), the same bit results from the sum of products of gcds at any admissible list of $k$ shifts, or from $P(M^k)$ for Pillai's function.

**Theorem.** Generating these bits on the specified short widths and complete classical factorization are equivalent by deterministic polynomial-time reductions. The reduction to (1) is nonadaptive after trial division. All bits use the same residual input. It suffices to take $\ell=O(b^2)$, where $b$ is the original input bit length, and at most $O(b^4)$ bits. The original two-coefficient predicate follows by the [local digit calculation](01-signatures.md). The bit (1) is a different predicate. No reduction in the opposite direction from general factoring to the original two-coefficient problem is claimed here.

## 1. Choosing the finite fields

Given $N\ge2$, for a proposed prime cutoff $T$ let $w\ge1$ be least with $(T+1)^{w+1}>N$. Use the first such prime cutoff satisfying
$$
                       \prod_{\ell\le T,\ \ell\ \mathrm{prime}}\ell>N^{w+2}.
                                                                  \tag{2}
$$
Remove all prime factors through $T$ including repetitions, leaving $M$. Stop if $M=1$. Then $r=\omega(M)\le w$. Every exponent $e$ in $p^e\parallel M$ satisfies $e<b<p$. To see why $T>b$ already holds, the product of primes through an integer $t$ is at most $4^t$. A proof is given below. Since $N\ge 2^{b-1}$ and $w\ge1$, for $b\ge4$ we have $N^{w+2}>4^b$. For $b=2,3$ the product through $b$ is at most 6 and $N^3\ge8$.

Here are elementary bounds on the size of this search. The product of primes through $t$ is at most $4^t$ by induction. For $t=2u$ the primes in $(u,2u]$ divide $\binom{2u}u\le4^u$. For $t=2u+1$ the primes in $(u+1,2u+1]$ divide $\binom{2u+1}u\le4^u$ since the two central terms are equal. For a lower bound use $\operatorname{lcm}(1,\ldots,t)\ge2^{t-1}$ from [note 82](82-small-degrees.md). Only primes at most $\sqrt t$ contribute extra powers and each such contribution is at most $t$. Thus the primorial is at least $2^{t-1}/t^{\sqrt t}$. Since $w\le b$, a cutoff of order $b^2$ suffices. The product changes at primes, and the smallest feasible $w$ is nonincreasing with the cutoff. Equivalently, take the last prime through a sufficiently large constant times $b^2$ and use the bound with $w=b$. Enumerating primes by trial division is polynomial in $b$ on this range.

## 2. Locally missing and merged labels

For $p^e\parallel M$ put $\alpha_p=e(p-1)/p$. As $0<e<p$, this lies strictly between $e-1$ and $e$. Different primes have different labels. Unequal exponents give disjoint open intervals, while for fixed exponent the label is strictly increasing with $p$.

Let $B=B_M$ of note 84. Then
$$
                  B(Z)=M\prod_{p\mid M}(1+\alpha_p Z).
$$
All its coefficients are positive integers, and each is at most $M^2$, since $B(1)=P(M)\le M^2$. For each prime $\ell\le T$ form the set $S_\ell$ of nonzero $k\bmod\ell$ with positive response to (1). Then
$$
                S_\ell=\{-1/\alpha_p\bmod\ell:
                                  p\mid M,\ \alpha_p\ne0\bmod\ell\}.    \tag{3}
$$
Zeros of the labels are omitted and repeated roots are counted only once. Both effects reduce the size strictly below $r$. No other loss occurs.

Define $a_p=e(p-1)$ and the nonzero integer
$$
       D=\prod_{p\mid M} a_p
            \prod_{\substack{p<q\\p,q\mid M}}|a_p q-a_q p|.
$$
Write $W_p=ep$ for the exponent attached to $p$ times $p$. Each $a_p\le W_p$ and each absolute difference is bounded by $W_p W_q$ since both terms are nonnegative and at most that product. Also $ep\le p^e$. Hence
$$
                   D\le\prod_{p\mid M} W_p^r\le M^r .
$$
Among the tested primes, $|S_\ell|<r$ holds exactly when $\ell\mid D$. The product of these primes is at most $M^r$. By (2) the other primes have product greater than $M^2$. Thus the largest observed cardinality is exactly $r$. Retaining the lists of this maximum cardinality detects every usable field without knowing $r$ or the factors in advance.

## 3. Recovery without matching individual roots between fields

For every retained field one has
$$
               B(Z)\equiv M\prod_{k\in S_\ell}(1-Z/k)\pmod\ell .
$$
The constant coefficient fixes the scaling. Combine these coefficient lists by ordinary integer Chinese remaindering until the product exceeds $M^2$. Least nonnegative residues are then the actual coefficients. There is no need to guess which roots in different lists correspond to the same prime.

For an explicit factor decoder form $R(X)=X^r B(-1/X)=M\prod_p(X-\alpha_p)$. To count roots strictly larger than a rational number $z$, count variations of the nonzero coefficients of $R(X+z)$. All its roots are real, giving equality in Descartes' rule as explained in [note 81](81-complete-kernel.md). For the $j$th largest root, first find its ceiling $e$ by integer bisection on $[0,b]$. Then find the first integer $h\ge2$ for which the root is at most $e(1-1/h)$, by bisection through $M$. The answer is $p$. This handles an exact equality at a bisection point. All coefficient, shift and comparison bit lengths and the number of bisections are polynomial in $b$.

Conversely the factors give (1) immediately by (3) for every admissible test. The same reduction works for a zero test on $P(M^k)$ alone by (3) of note 84, as $M$ is a unit in the chosen fields. Even though $M^k$ is large, its bit length is polynomial in $b$.

## 4. What the tests actually computed

For the first ten inputs in the [zero table](window-zeros.csv), I formed each short sum by scanning the full period of gcds and multiplying shifted copies. This took 163,534,868 individual positions over all widths. The 4,184 response bits included 266 zeros. Of 164 fields, 39 lost at least one label. There were 43 omitted labels and six mergers beyond the first representative. All ten reconstructed polynomials and factor lists agreed.

For four larger inputs through 433 bits, the generator used the supplied factors to form the polynomial, then computed the 12,243,648 bits by testing its values. The recovery used the same decoder. The largest multiplicity was 11, and the largest number of distinct primes was nine. No full-period scan was made at those sizes. The [replay instructions](REPLAY.md) describe both groups separately.

The bottleneck is producing the zero sets from $M$ in time polynomial in $b$. A scan takes $M$ terms per width. Testing the displayed local conditions assumes the information sought. The proof is a reduction with an efficient converse.
