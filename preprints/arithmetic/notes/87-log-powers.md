# Deterministic factor recovery from leading digits of small powers

Research derivation • 14 December 2026

Put $I(n)=\sigma(n)/n$, the sum of the reciprocals of the positive divisors of $n$. An integer is abundant if $I(n)>2$.

**Theorem.** For a $b$-bit integer $N\ge2$ let $w$ be the largest integer with $(w+1)!\le N$. Given approximations to
$$
                I(N^j),\qquad 6\le j\le 4w+4,                  \tag{1}
$$
each with absolute error at most $2^{-10b-12}$, complete factorization is deterministic polynomial time in $b$ for polynomial-length inputs. The observations are nonadaptive. Fixed-point numbers with $O(b)$ bits per observation suffice. In particular exact ordinary divisor sums on this same list of powers suffice.

[Note 88](88-abundance.md) uses the leading precision in an improved reduction to abundance decisions. Both theorems concern the amount of data required. An efficient general implementation of the abundance decision is unknown here.

## 1. Why a logarithmic difference helps

For odd $M>1$ put $\mathcal R=\{p^e:p^e\parallel M\}$. We write $R_p=p^e$. Factoring the finite geometric series at each prime gives
$$
               I(M^j)=\prod_{p\mid M}
                    \frac{1-p^{-1}R_p^{-j}}{1-p^{-1}} .
$$
The product expansion itself contains mixed terms from different primes with alternating signs. Instead take the logarithm of a ratio of two successive values. Expanding $\log(1-x)=-\sum_{h\ge1}x^h/h$ at arguments of absolute value less than one gives exactly
$$
 s_j=\log\frac{I(M^{j+1})}{I(M^j)}
      =\sum_{p\mid M}\sum_{h\ge1}
                \frac{1-R_p^{-h}}{h p^h}\,(R_p^h)^{-j}.         \tag{2}
$$
All contributions are positive. There are no products between distinct primes. The locations $R_p^h$ are distinct by unique factorization. For $D=\min\mathcal R$, every extra location with $h\ge2$ is at least $D^2$. The leading weight is $(1-1/D)/p\ge 2/(3D)$ and all weights are at most one. This is precisely case B of the [positive moment lemma](86-positive-moments.md).

The first distinction is between the least prime and the least **full prime power**. For example at $3^5\cdot5^3\cdot7\cdot11$ the extraction order is $7,11,125,243$. No guessed prime-power exponents are needed.

## 2. Reconstruction and reuse

Start by dividing out all twos. At any stage the remaining input $M$ is coprime to the removed part $A=N/M$, whose complete factorization is available. For each required $j$ divide the original approximation by the exact known $I(A^j)\ge1$. The result approximates $I(M^j)$ with at most the original absolute error. Always start with the original table to avoid an accumulation of rounding errors.

Use (2) for $6\le j\le4w_M+3$ where $w_M$ is the factorial bound on $M$. [Note 86](86-positive-moments.md) gives the least full prime power by positive definiteness tests and bisection. Find its largest exact integer root exponent by checking through $b$ using integer roots. The base at that exponent is prime, because the recovered block is a prime power. Divide out that block. Repeat until the residual is 1. Each pass removes at least one prime, uses no new observations, and involves matrices of side at most $2w-1$.

## 3. Precision with rational operations only

Let $Q=2^{10b+7}$ and $\epsilon=1/(32Q)$. All true abundancy indices are at least one. By the derivative of the logarithm on $[1/2,\infty)$, the two approximate inputs of (2) cause error at most $4\epsilon$ in the log difference.

For a simple uniform way to approximate that logarithm, write the ratio of the approximate indices as $1+z$. The true ratio is between 1 and
$$
       \prod_{p\mid M}(1-p^{-1}R_p^{-j})^{-1}
       \le\left(1-\sum_{t=2}^\infty t^{-7}\right)^{-1}
       \le (1-1/96)^{-1}.
$$
The sum bound uses the first term plus the integral from 2 onwards. Since $\epsilon<1/100$, the approximate ratio has $|z|\le1/2$. Use the first $L=\log_2 Q+6$ terms of the ordinary series for $\log(1+z)$. The discarded absolute sum is at most $2^{-L}$. Exact rational evaluation costs polynomially many bits.

In the tests, an integer version used scale $B=128LQ$. Start with $v_0=B$ and set $v_i=\lfloor z v_{i-1}\rfloor$. By contraction, $|v_i-Bz^i|\le2$. Use the alternating sum of $\lfloor v_i/i\rfloor$ with signs $(-1)^{i+1}$, divided by $B$. Its additional error is at most $3L/B$. Rounding to the nearest multiple of $1/Q$ gives total error at most
$$
          4\epsilon+2^{-L}+3L/B+1/(2Q)<1/Q.
$$
The lemma permits $2/Q$. This proves the stated precision. The index $I(N^j)$ is bounded by the harmonic sum through $N^j$, hence its integer part also fits in $O(b)$ bits. The largest exponent in (1) is $O(b/\log(b+1))$, and the largest integer $N^j$ uses $O(b^2/\log(b+1))$ bits.

## 4. Comparison with the published preprint

The starting point for this comparison is Joseph M. Shunia, [Deterministic integer factorization from abundance decisions, Theorem 3.1 and Corollary 5.1](https://arxiv.org/pdf/2611.34242#page=7). Theorem 3.1 reconstructs from exact ordinary divisor sums on a consecutive list beginning at an exponent quadratic in the input length. [Corollary 5.1](https://arxiv.org/pdf/2611.34242#page=14) shortens the list after accounting for small factors. Write $u=b/\log(b+1)$ and suppress constant factors.

| Deterministic reconstruction | Number of powers | Maximum exponent | Observation supplied per power |
|---|---:|---:|---|
| Shunia, Theorem 3.1 | $O(b)$ | $O(b^2)$ | exact $\sigma$ |
| Shunia, Corollary 5.1 | $O(u)$ | $O(u^2)$ | exact $\sigma$ |
| Equations (1) and (2) above | $O(u)$ | $O(u)$ | $O(b)$ leading bits of $I$ |

The comparison is with these specific statements. The idea of using divisor sums on powers is Shunia's in this comparison. The change here is to remove mixed terms by (2) and use a positive quadratic form with an explicit error margin. This avoids a separate search for a spectral gap and rounding a recurrence. Historical priority for the improvement has not been established. This is a mathematical derivation with finite checks, without external review or machine-checked proof.

For odd inputs there is also a fixed-dimensional lattice interpretation. By Jacobi's four-square formula, the count of ordered, signed representations of $N^j$ by four integer squares is $8\sigma(N^j)$. See [Bach, Miller and Shallit, section on representations by four squares](https://www.cs.cmu.edu/~glmiller/Publications/Papers/SumsofDivisorsPerfectNumbersandFactoring.pdf#page=8). Thus the same theorem needs only approximations to those counts divided by $8N^j$. This does not provide an efficient way to count the representations.

## 5. Tests

The [logarithmic table](log-powers.csv) contains 517 inputs, including all odd integers from 3 through 1023 and six larger examples. Exact observations were generated with known factors and then perturbed. The tests used 8,275 input powers across distinct inputs. All 1,545 full recoveries succeeded, including 2,726 primary extractions. In 4,020 checks the integer series calculation was independently compared with high-precision real logarithms of the exact ratios. The 65-bit case used powers through 80. The generator for these tests had the factors. Only the decoder was tested as a factor-recovery procedure.
