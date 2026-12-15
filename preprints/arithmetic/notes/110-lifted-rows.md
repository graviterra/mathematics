# Recovering a signature at the next power of the modulus

Research derivation • 14 December 2026

When the ordinary rows of the two-coefficient predicate lose a prime, their counterparts at a power of the input can recover it. Only the original decision bit is used. No principal minors or auxiliary count queries are required. This is a conditional recovery theorem with a precisely stated sufficient condition, not a way to evaluate the bit itself.

## 1. The first unpaid level

Take $N>1$ odd with at least two distinct prime factors. Use its original bit length $b$ for the signature columns. Write $e_p=\nu_p(N)$ and $v_p(j)=\nu_p(C_j)$, and put
$$
       a_j=\min_{p\mid N}\left\lfloor v_p(j)/e_p\right\rfloor,
       \qquad h=a_j+1 .
$$
The scalar $a_j$ is learnable without the factors given the oracle. It is the largest $a$ with $N^a\mid C_j C_1$, since $C_1=2$. Test positive $a$ by binary search up to $j$ because $v_p(j)\le j$ by the digit formula. The index bound is handled in section 2.

Now test $N^h\mid C_j C_i$ at $1\le i\le b$. Each prime attaining the minimum requires
$$
                   v_p(i)\ge e_p-(v_p(j)\bmod e_p).
$$
All other primes already have sufficient valuation. Thus a sufficient condition for this row to be exactly $D_p$ is

* just one prime $p$ attains the minimum at $j$, and
* its remainder is $e_p-1$.

For a squarefree input this is simply a unique minimum among the ordinary integer valuations $v_p(j)$. The minimum can be positive. The recovered row has length $b$ and the [decoder](01-signatures.md) uses $N$, regardless of the larger modulus in each query. Verify proper divisibility. No test of uniqueness is needed in the algorithm.

Scanning $1\le j\le J$ uses $O(J(b+\log(2J)))$ calls of polynomial bit length if $J$ is polynomial in $b$. Any verified proper divisor is useful. To infer a complete factorization by recursion one needs a successful split at every composite node, after prime and perfect-power checks. [Note 109](109-almost-all.md) proves this on a density-one set even without lifting, after small-prime removal. The present criterion is wider on individual examples.

## 2. A short way to legalize the queries

Suppose $j$ exceeds the bit length of $N^a$ for a positive trial exponent $a$. Compute $g=\gcd(N,2^j-1)$. If it is proper, return the split. Otherwise take
$$
         D=\begin{cases}2^j-1&g=1,\\ 2^j-3&g=N.\end{cases}
$$
In the second case $D$ is coprime to $N$ since $N$ is odd. Every prime divisor of $D$ exceeds the offset in its definition, since $3\nmid2^j-3$. Thus for every prime power $r$ dividing $D$ the quotient $\lfloor2^j/r\rfloor=D/r$ is odd. Consequently $D\mid C_j$. The new modulus $DN^a$ has at least $j$ bits and
$$
                [DN^a\mid C_jC_i]=[N^a\mid C_jC_i].
$$
This is enough to legalize arbitrary polynomially bounded row indices even during binary search. The more extensive padding in [note 11](11-padding.md) serves a different purpose, shrinking the index relative to total input length. Here the added length is only $O(j)$.

## 3. What the original row concealed

For $N=54899=13\cdot41\cdot103$, the unlifted row experiment in note 109 failed. At $j=14$ the three valuations have their unique minimum at 13, one level below the requirement for $N^2$. The row $[54899^2\mid C_{14}C_i]$ for $i=1,\ldots,16$ gives the word $5055$. The decoder returns 13.

The ten cases in [the failure table](row-failures.csv) all met the sufficient condition. Eight needed the square, one the cube and one the original exponent with a larger allowed index. At $N=201347$, $j=19$ required the coprime extra divisor $524287$. [The modular replay](lifted-products.csv) evaluated all 175 bits by streaming the numerator and denominator of each binomial modulo the actual query modulus with nonunits separated. This check has exponential cost in the index. It avoided forming any full coefficient. It used known prime divisors for the modular reference calculation.

## 4. A precise warning about extrapolation

[The valuation census](lifted-census.csv) covered all 208,293 odd integers through 500,000 having at least two distinct prime factors. For each input the sufficient condition held at some $j\le2b$. Of these, 208,117 qualified by $b$. The first successful exponent $h$ exceeded one in 730 cases and 142 row indices exceeded the bit length of $N^h$. This was a search using reference valuations, not an oracle implementation.

The cutoff $2b$ is **false in general**. At
$$
                        N=3^{17}\cdot5=645700815
$$
the input has 30 bits. The first successful $j$ is 104 with $h=2$ and $p=3$. One can reproduce this finite counterexample by taking all $1\le j\le104$, computing $v_3(j)$ and $v_5(j)$ by repeated division of $2^j$ and summing the low quotient bits. Check the disjunction
$$
  \big(v_3(j)\equiv16\bmod17\ \land\
           \lfloor v_3(j)/17\rfloor<v_5(j)\big)
       \quad\text{or}\quad
           v_5(j)<\lfloor v_3(j)/17\rfloor .
$$
It first holds at 104. The abrupt changes in valuation matter. For example $v_3(45)=15$, $v_3(46)=17$, $v_3(47)=13$. An intermediate integer level need never have been visited in that excursion. This particular input is easy by trial division. The counterexample addresses the proposed uniform cutoff on the stated raw input family only.

No proof here bounds the first successful index by a polynomial on every residual input. Even a universal isolation theorem would give a reduction to the original predicate. The problem of evaluating its answers from the modulus remains open.
