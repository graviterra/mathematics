# Factorization from two tests on a quadratic rational sum

Research derivation • 14 December 2026

One can keep the same rational function at every scale and every modulus. For odd $N>1$ of bit length $b$, put
$$
 f_N(x)=\frac N{N+x^2},\qquad
 H_i=\sum_{x=1}^{2^i}(-1)^{x-1} f_N(x)=A_i/B_i,\qquad 1\le i\le b ,
$$
in lowest terms with $B_i>0$. Define two outputs
$$
        G_{i,u}=\gcd(N,(A_i-u B_i)^b),\qquad u\in\{0,1\}.       \tag{1}
$$
A prime dividing the reduced denominator occurs in neither output. The entire rational number need never be printed.

**Theorem.** Given access to (1), deterministic classical polynomial-time arithmetic and $O(b^2)$ queries suffice to factor every positive integer of bit length $b$. Even the task restricted to returning rows through the first split on odd nonsquares is equivalent under polynomial-time reductions to factoring. The unrestricted sums have an elementary evaluation with polynomial space and exponential worst-case time. No polynomial-time algorithm for generating the required outputs is established here.

## 1. Odd and even multiplicities do different jobs

Write $p^e\parallel N$, $D_p=p^{\lceil e/2\rceil}$. For odd $e=2a-1$, the valuations of $N$ and $x^2$ never agree. When $p^a$ divides $x$, divide the denominator by $N$ and the ratio is 1 modulo $p$. Otherwise divide by $x^2$ and it is 0. As $D_p$ is odd, the signs on its multiples alternate starting at plus. Thus the denominator of $H_i$ is a unit at $p$ and
$$
           H_i\equiv \left(\left\lfloor 2^i/D_p\right\rfloor\bmod 2\right)
                       \pmod p.                               \tag{2}
$$
The entire block $p^e$ belongs to the corresponding output in (1). When $e=1$ and $2^i<p^2$, this is exactly the single carry determining divisibility of $C_i$ by $p$.

For even $e=2a$, let $K=2^i$ first reach $D_p=p^a$. Earlier rows have residue zero at $p$. Now $D_p\le K<2D_p$, so all but one term have residue zero. The exceptional term has positive sign and equals
$$
                         \frac{c}{1+c},\qquad c=N/p^e.
$$
If $1+c$ is a unit this is neither zero nor one modulo $p$. Otherwise it has negative valuation and adding integral terms preserves that valuation. In both cases $p$ is absent from both outputs. This conclusion needs no rule for later rows at an even multiplicity.

For example at $N=45$, $K=4$, the term at 3 is $5/6$ and the reduced sum has a denominator divisible by 3. The component at 5 is zero. The outputs are 5 and 1.

## 2. A deterministic algorithm and its converse

Strip powers of two. Stop at 1. On an odd perfect square factor its integer square root and repeat the list twice. Otherwise some prime has odd multiplicity, guaranteeing that each row includes at least one prime in one output. Process the rows in increasing order.

* If either output is strictly between 1 and $N$, factor it and its complementary divisor recursively. The exponent in (1) makes such a split coprime.
* Any even multiplicity forces a split by its first crossing, because then some prime is absent from both outputs.
* If there was no split all multiplicities are odd and all primes have the same bit in every row. Form $U$ from the bits $[G_{i,1}=N]$ in order, most significant first. For each $p$ the word in (2) is $U=\lfloor2^b/D_p\rfloor$. Since $D_p\mid N$ and $N<2^b$,
$$
                N/D_p=\left\lceil NU/2^b\right\rceil .           \tag{3}
$$
Indeed, the number inside the ceiling is at most the integer $N/D_p$ and less than one unit below it. Distinct primes have distinct $D_p$, so there is only one prime. Recover $D_p$ by (3), then $p=D_p^2/N$ because $e=2a-1$. Divide to obtain the multiplicity.

There are at most $b$ prime factors counted with multiplicity. Counting square-root branches with repetition gives a tree with $O(b)$ nodes after stripping twos, each using at most $2b$ queries. The resulting factors decide the original predicate by [the carry formula](01-signatures.md).

Conversely, if the factorization of an odd nonsquare is supplied, use (2) at every odd multiplicity and the zero or absent rule at every even multiplicity through the first crossing of any of them. Multiply the applicable full prime powers. A split has then occurred or there were no even multiplicities. This computes exactly the specified stopping output, including a complete table if no split occurs, in polynomial time. This converse makes no claim about evaluating later rational residues at even multiplicities.

## 3. How much modular precision is sufficient?

Let $D=N^{2b+1}$, $U_*=ND$. For $q=N+x^2$ and $r=\gcd(D,q)$, $q<2^{2b+1}$, so $r$ includes every power in $q$ of primes dividing $N$. The inverse of $q/r$ exists modulo $U_*$. Compute
$$
 T_i=\sum_{x=1}^{2^i}(-1)^{x-1}(U_*/r)(q/r)^{-1}\pmod {U_*}.
$$
This represents $D H_i$ after cancellation. For $u=0,1$ set
$$
 v_u=\frac{\gcd(T_i-uD,U_*)}{\gcd(T_i-uD,D)},\qquad
 G_{i,u}=\gcd(N,v_u^b).                                      \tag{4}
$$
At $p^e\parallel N$ the valuation of $v_u$ is the valuation of $H_i-u$ clipped to the interval $[0,e]$, by subtracting the two truncated valuations. Positive valuation is exactly divisibility of $A_i-uB_i$ by $p$. This proves (4), including at poles. There are $O(b^2)$ bits of precision, but a direct sum still has up to $2^b$ terms.

The [scan](quadratic-prefix.csv) covered all 2,047 odd inputs from 3 through 4,095 and 22,528 rows including those after a split. It checked 39,896 odd-multiplicity bits and 330 first crossings of even multiplicities, 108 of which involved a pole at that prime. For all 255 odd inputs through 511 both gcds were checked against direct exact rational summation. Recursive recovery agreed with trial division on every integer from 2 through 4,095.

## 4. An efficient real approximation can discard the entire answer

Let $E$ shift the argument by one, $K=2^i$, and define
$$
        g_m=\frac12\sum_{r=0}^{m-1}((1-E)/2)^r f_N,\qquad
        V_m=g_m(1)-g_m(K+1).
$$
Multiplying the geometric sum by $1+E$ gives $f_N-((1-E)/2)^m f_N$. Summing with alternating signs telescopes because $K$ is even. For $s=\sqrt N$ and $\iota^2=-1$, use
$$
 f_N(x)=\frac{\iota s}{2}
       \left(\frac1{x+\iota s}-\frac1{x-\iota s}\right),\qquad
 (1-E)^m\frac1{x+z}=\frac{m!}{\prod_{j=0}^m(x+z+j)}.
$$
The second identity follows by one subtraction at each step. Each factor for $z=\pm\iota s$ has absolute value at least $s$. Hence
$$
                     |H_i-V_m|\le\frac{K m!}{(2\sqrt N)^m}.      \tag{5}
$$
For an absolute error below $2^{-t}$ take $m=b+t+2$ if $N\ge m^2$. Otherwise directly sum $K\le 2^b\le 2N<2m^2$ terms. Either way the number of rational operations and bit lengths, including the products of the input denominators, are polynomial in $b+t$.

There is a precise modular failure. Let $N=pq$ for odd primes satisfying
$$
         m<p,\quad K/2<p\le K<q,\quad K+m<\min(2p,q).
$$
All arguments used in $V_m$ lie in $1,\ldots,m$ and $K+1,\ldots,K+m$. None is divisible by $p$ or $q$. All the rational terms therefore have numerator divisible by $N$ and denominator coprime to $N$ after cancellation. The dyadic weights have unit denominators too. Thus $V_m=0\bmod N$, whereas by (2)
$$
               H_i-V_m=1\bmod p,\qquad H_i-V_m=0\bmod q.
$$
The entire distinguishing residue is in the error. This defeats simply reducing this approximant modulo $N$. It does not exclude an alternative calculation of the error.

The [precision table](quadratic-approximation.csv) gives 15 direct comparisons on five small products and 21 larger checks of the inequalities and approximants using certified prime pairs. In the 2,048-bit case $K=2^{1024}$, $m=6$ suffices for absolute error below $2^{-4096}$. The reduced approximant has a 24,559-bit denominator and numerator divisible by $N$. Its error still has the two different residues above. The large exact sums were inferred locally from (2), without enumerating their summands.
