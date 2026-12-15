# Recovering a divisor from mixed modular agreements

There is a contribution to error correction that costs no predictions. For the unknown divisor $p$ of $N$, the residue of $p$ modulo **part** of $N$ is already known. It is zero modulo $p$ itself. One can put that information into the same lattice as noisy residue guesses at auxiliary primes. This produces a deterministic polynomial-time algorithm on a new promise family in these notes. It takes only the ordinary input. For semiprimes it answers **all** choices of the two indices in the family.

The argument combines established methods. See [Galbraith, chapter 19, especially CRT decoding with errors](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch19.pdf), [Bernstein on simultaneous height bounds](https://cr.yp.to/ntheory/smallheight-20080502.pdf), [Cohn and Heninger on ideal versions of small roots and decoding](https://arxiv.org/abs/1008.1284), and [Lenstra, Lenstra and Lovász on lattice reduction and polynomial factorization](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf). The proof gives the exact gain and finite certificates used here. Historical novelty has not been established.

## 1. A sufficient condition without knowing the successful moduli

Let the unknown integer $x$ lie in $[-S,S]$ for a positive integer $S$. Supply pairwise coprime moduli $M_j\ge2$, monic integer polynomials $f_j$ of positive degrees $d_j$, and nonnegative integer multiplicities $m_j$. Write
$$
   G_j(x)=\gcd(M_j,f_j(x)),\qquad J(x)=\prod_j G_j(x)^{m_j}.
$$
The $G_j$ and $J$ are **not** supplied. Choose dimension $n$ with $d_jm_j\le n$ for every $j$. The procedure returns every such integer $x$ for which
$$
 J(x)>\sqrt n\,2^{(n-1)/4}
 \left(S^{n(n-1)/2}\prod_j M_j^{d_jm_j(m_j+1)/2}\right)^{1/n}.
 \tag{1}
$$
Extra roots are permitted and checked. The cost is polynomial in $n$, $\log(2S)$ and the total explicit input length.

For $t=0,\ldots,n-1$ put
$$
 u_j=\min(m_j,\lfloor t/d_j\rfloor),\qquad A_t=\prod_j M_j^{m_j-u_j}.
$$
Make a degree-$t$ polynomial $B_t$ with leading coefficient $A_t$. Choose its lower coefficients by Chinese remaindering so
$$
 B_t(X)\equiv A_t f_j(X)^{u_j}X^{t-d_j u_j}\pmod {M_j^{m_j}}
$$
coefficientwise for all $j$ with $m_j>0$. Monicity makes the leading coefficient compatible. Evaluation at any integer $x$ now gives a multiple of $G_j(x)^{m_j}$ since the leading multiplier supplies $m_j-u_j$ copies and the power supplies $u_j$ copies. Coprimality gives divisibility by $J(x)$ for every integer combination of these polynomials.

Scale coefficient column $i$ by $S^i$. The lattice determinant is the expression in parentheses in (1). Indeed the diagonal entries are $A_tS^t$, and each positive exponent $m_j,m_j-1,\ldots,1$ occurs $d_j$ times. The standard $3/4$ LLL bound, followed by Cauchy–Schwarz, gives a nonzero combination $H$ with
$$
 |H(x)|\le \|H\|_S:=\sum_i |H_i|S^i
 \le\sqrt n\,2^{(n-1)/4}\det^{1/n}.
$$
Thus (1) implies exact integer vanishing. Factor $H$ over the rationals to list the integer roots. The coefficients can be chosen with polynomial bit length by reducing all lower coefficients modulo the product of the $M_j^{m_j}$. All inputs to LLL and the resulting polynomial have polynomial bit length.

The observed norm gives an independent refinement. For **every** omitted $x$ in range one has $J(x)\le\|H\|_S$. For linear $f_j=X-a_j$ the certificate is directly checkable by expanding $H(a_j+Z)$. The coefficient of $Z^i$ must be divisible by $M_j^{m_j-i}$ for each $i<m_j$. This condition suffices on its own for the divisibility proof.

## 2. Using the unknown agreements efficiently

Write all logarithms in base two, $L_j=\log M_j$ and $g_j=\log G_j(x)$. With a fixed number of tests, polynomially bounded lengths and degrees in the input length $b$, any fixed $C\ge0$ permits recovery whenever
$$
 \boxed{\displaystyle \sum_j\frac{g_j^2}{d_j L_j}\ge\log S-C\log b.} \tag{2}
$$
Here (2) is a promise on the target. There is no need to estimate any $g_j$.

To prove it put $m_j^*=ng_j/(d_jL_j)$ and consider the floors of these quantities. They are among the polynomially many multiplicity tuples to try. Completing the square gives
$$
 \sum_j\left(m_jg_j-\frac{d_j L_j}{2n}(m_j^2+m_j)\right)
 \ge \frac n2\sum_j\frac{g_j^2}{d_jL_j}
 -\sum_j\left(\frac{d_jL_j}{2n}+\frac{L_j}{2}\right).
$$
Choose $n\ge 16(1+\sum_j d_j\operatorname{bitlength}(M_j))$, taking the smallest such integer. A score at least $\log S+4$ more than pays the negative terms and the $(n-1)/4+\frac12\log n$ loss in (1), since the scale costs only $(n-1)\log S/2$. To obtain this margin from (2) either enumerate a polynomial-size interval or subdivide into intervals of radius $\lfloor S/(16 b^{\lceil C\rceil})\rfloor\ge1$ and translate all polynomials at each center. The number of intervals is polynomial. Translation preserves the leading coefficients, degrees and actual gcds. This proves the endpoint with fixed polynomial slack.

For many tests one cannot generally enumerate all multiplicities this way. One option is to prescribe rational public weights $0\le t_j\le1/d_j$ and take $m_j=\lfloor nt_j\rfloor$. The same calculation uses the score
$$
 \sum_j(2t_jg_j-d_jL_jt_j^2).
$$
Indeed the floor can lose at most $\sum_j L_j$ from the linear term before normalization and can only decrease the quadratic cost. The extra linear cost from $m_j^2+m_j$ is at most $\sum_j L_j/2$. The same choice of $n$ and margin works. The loss relative to the ideal score is exactly $\sum_j d_jL_j(t_j-g_j/(d_jL_j))^2$. This version allows polynomially many tests with no exponential parameter search.

## 3. A concrete family from the input alone

Take the target to be a proper divisor $p$ and include $(N,X)$ as one test. At the target this contributes $(\log p)^2/\log N$. Try all dyadic upper scales for $p$, using the first power of two at least $p$ in the proof. If $\beta=\log p/\log N$, the remaining requirement up to constant slack is
$$
       \beta(1-\beta)\log N\le \tfrac14\log N.
$$
Thus one further linear test $(M,X-A)$, with $\gcd(M,N)=1$, suffices whenever
$$
       (\log\gcd(p-A,M))^2 \ge \tfrac14 \log N\log M.             \tag{3}
$$
This statement includes divisors smaller and larger than $\sqrt N$. No particular divisor is designated for the algorithm.

For an explicit rule take $M$ to be the longest initial product of odd primes starting at 3 that satisfies $M^2\le N$. When it is empty the input is bounded. A nontrivial gcd of $N$ and $M$ already splits $N$. Otherwise choose $0\le A<M$ by
$$
 A\equiv\begin{cases}1&r\equiv1\bmod4,\\-1&r\equiv3\bmod4\end{cases}
 \pmod r,\qquad r\mid M,\quad r\ \text{prime}.
$$
Now $G=\gcd(p-A,M)$ combines a specified portion of $p-1$ and a different portion of $p+1$. In particular $G\ge N^{1/\sqrt8}$ suffices. Generation is polynomial. For even $T$, the largest binomial coefficient in row $T$ is at least $2^T/(T+1)$ and divides the product over primes $\ell\le T$ of their largest powers at most $T$, by the carry count. The latter is at most $T^{\pi(T)}$. Consequently already $T$ of order $b^2$ contains enough primes. This argument is only for counting available primes. It requires no construction of a large coefficient. The first omitted prime is polynomially bounded, so $\log M=\frac12\log N-O(\log b)$.

One split answers every query for a semiprime, using [the valuation formula](01-signatures.md). For a general integer the same conclusion holds if the procedure can split every composite encountered down the recursion tree, checking primality at each step. A single successful split need not imply this property.

## 4. Seven constructed tests

We generated balanced inputs $N=pq$ where the fixed pattern matches substantial pieces of both neighbors of $p$. In each case **both** $\gcd(p-1,M)^2<p$ and $\gcd(p+1,M)^2<p$. The decoder received only $N$ and used $n=5$, multiplicities 2 and 4, $S=\lfloor\sqrt N\rfloor$, center zero. The determinant is $S^{10}N^3 M^{10}$. This is a degree-at-most-four calculation even on the 782-bit input.

| Input bits | Bits in $p$ | Bits in $G$ | Guaranteed margin in bits | Observed margin in bits |
|---:|---:|---:|---:|---:|
|177|88|78|24|33|
|228|114|100|32|43|
|294|147|127|34|45|
|336|168|147|48|63|
|394|197|174|62|80|
|513|256|226|81|103|
|782|391|345|124|158|

Margins are floor logarithms of $p^2G^4$ divided by the right side of (1), or by the actual norm, respectively. All seven polynomials passed the stronger worst-case inequality. The two neighboring gcds separately miss even the balanced scale $N^{1/4}$ in raw size. This comparison does not exclude faster procedures for these structured inputs. In particular we only tested five ordinary power and five Lucas gcds at the single exponent $(2M)^b$ per input. None of the 70 gcds split an input.

After recovery, binary quotient digits and addition carries independently agreed on every local signature. They gave 171,389 positive answers out of 657,649 unordered queries including repetitions. The middle windows contained 24,621 positives out of 42,365. These are comparisons of digit formulas for large indices, with no expanded coefficients.

The [generation and primality certificates](mixed-inputs.csv), [actual polynomial coefficients](mixed-polynomials.csv), [query totals](mixed-audit.csv) and [replay procedure](REPLAY.md) separate design, solving and verification. These seven engineered examples demonstrate a sufficient condition. They provide no estimate of its prevalence or proof of universal coverage.
