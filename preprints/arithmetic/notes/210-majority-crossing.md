# A single majority comparison and the location of a nonunit

Research derivation • 15 December 2026

There is a second use of [the alternating product](209-alternating-masses.md). Keep ordinary gcds, drop the prime-power saturation, and retain only one bit. Define for odd $N>1$ and $0\le T<N$
$$
 A_N(T)=\prod_{k=1}^T\gcd(k,N)^{(-1)^{k+1}},\qquad
 B_N(T)=[A_N(T)^2>N].
$$

**Theorem.** A deterministic polynomial-time procedure for this bit would give deterministic polynomial-time factorization and hence all the averages. For a split it suffices to find one positive endpoint on a predetermined polynomial-size list, followed by at most $b$ adaptive comparisons, $b$ the bit length. Conversely, the factors supply each bit in polynomial time. The theorem does not supply a fast comparison. The direct calculation still takes up to $N-1$ steps.

## 1. Two uses of the same bit

Every prime power level $m=p^h$ for $1\le h\le\nu_p(N)$ contributes one copy of $p$ at its multiples. Signs alternate along each such progression. Thus at every endpoint
$$
        A_N(T)=\prod_{p^h\mid N,\ h\ge1} p^{\,\lfloor T/p^h\rfloor\bmod 2}
                   \ \mid\ N.                                      \tag{1}
$$
Here and below a level $p^h$ contributes once. At even $T$ these are exactly the first $\nu_p(N)$ terms in the factorial valuation of $\binom T{T/2}$. This truncates the list of levels before adding their contributions. Taking the gcd of the ordinary central binomial with $N$ instead caps the sum after all levels have been included and can give a different answer.

For $N=pq$, $p<q$ prime, the bit equals $\lfloor T/q\rfloor\bmod2$ since $q>\sqrt N>p$. In general it is a weighted majority of square waves with weights $\log p$ and one wave per prime power level. A tie is possible only on a square input.

Once $B_N(T)=1$, bracket it with $B_N(0)=0$. Bisect, retaining endpoints with opposite bits. No monotonicity is needed. At adjacent unequal endpoints $k-1,k$, the sole update multiplies or divides by $\gcd(k,N)$. Hence $1<\gcd(k,N)<N$ because $k<N$. A single true change anywhere is enough. This is why the bit can be used without extracting any local frequency or reconstructing $A_N(T)$.

## 2. Why a polynomial list always contains a positive endpoint

Remove even factors, primes, and perfect powers in the usual way, and trial divide through $H=1024 b^2$ before this step. We can thus assume at least two distinct primes, all greater than $H$. The proof uses a rational grid as in [note 49](49-loudness.md), here only to certify a crossing.

Index the $s\le b$ levels by $m_i=p_i^{h_i}$ and put
$$
  c_i=N/m_i,\qquad w_i=\log(p_i)/\log N,\qquad c_0=1 .
$$
Then $\sum_{i=1}^s w_i=1$. All $c_i$ including $c_0$ are distinct odd integers. For distinct $i,j$ and $1\le |a|,|d|\le H$,
$$
                         a c_i-d c_j\ne0.
$$
Indeed the reduced ratio of the two $c$'s contains a prime larger than $H$ in its numerator or denominator. Each such nonzero difference has absolute value at most $2HN$, hence at most $b+\lceil\log_2(2H)\rceil$ distinct prime divisors. Choose the first
$$
    1+b+(b+1)^2(2H)^2\big(b+\lceil\log_2(2H)\rceil\big)
$$
odd primes greater than $2H$. At least one $r$ divides neither $N$ nor any of those differences. No difference has to be constructed. This is a polynomial-size list of polynomial-magnitude primes. For example the bounds $4^u/(2u+1)\le \binom{2u}u\le(2u)^{\pi(2u)}$ follow from the largest binomial term and the at-most-one carry per prime power. They suffice to give a polynomial limit for a sieve. One can stop earlier on a trial factor or a successful comparison.

For such an $r$, on the integers modulo $2r$ put
$$
       X(j)=(-1)^{\lfloor [j]_{2r}/r\rfloor},\qquad
       X_i(j)=X(c_i j),\qquad Y(j)=\sum_{i=1}^s w_i X_i(j).
$$
At $0\le j<r$ and $T=\lfloor jN/r\rfloor$,
$$
            X_0(j)=1,\qquad Y(j)=1-2\log A_N(T)/\log N .
$$
All waves change sign upon adding $r$ to $j$. Therefore $Z=X_0Y$ consists of two identical copies of this normalized comparison. A negative value anywhere gives the required positive bit in the first copy.

### A quantitative margin

Use normalized discrete Fourier coefficients on the $2r$ points, so the squared norm is the uniform mean square. A geometric series gives zero constant term and zero even frequencies for $X$. At odd signed frequency $a$, $0<|a|\le r$, the magnitude is
$$
             \frac{1}{r|\sin(\pi a/(2r))|}\le 1/|a|.
$$
The tail past $H$ has squared norm at most $2/H$ by summing reciprocal squares. Multiplication by each $c_i$ permutes the grid. The truncated spectra of different waves are disjoint by the choice of $r$, including the reference wave $X_0$. Dropping the tail from the first wave against the complete second, then the second against the truncated first, gives by Cauchy–Schwarz
$$
               |\mathbb E X_i X_j|\le 2\sqrt{2/H}\le 1/(8b)
                        \quad (i\ne j).
$$
It follows that
$$
 \mathbb E Z\le 1/(8b),\qquad
 \mathbb E Z^2=\mathbb E Y^2\ge \sum_i w_i^2-1/(8b)\ge 7/(8b).
$$
For $0\le z\le1$, $z^2-z\le0$. For $-1\le z<0$, $z^2-z\le2|z|$. Since $\mathbb E(Z^2-Z)\ge3/(4b)$, at least a fraction $1/(4b)$ of positions have $Z<-1/(8b)$. At these positions
$$
                       A_N(T)>N^{1/2+1/(16b)} .
$$
Thus it suffices to try $1\le j\le(r-1)/2$ at each grid prime, since $j$ and $r-j$ give the same signs in the first copy for nonzero $j$. To check this, $\lfloor (r-j)c_i/r\rfloor=c_i-1-\lfloor j c_i/r\rfloor$ and $c_i$ is odd.

**Precision.** The witness has a margin even if values very close to the threshold are ambiguous. A deterministic bit which is a fixed function of $N$ and the state $A_N(T)$, zero at state one and one above the displayed bound, works equally well. This includes a suitably coarse logarithmic quantization. Arbitrary errors depending on the position can introduce false transitions at units, so the proof gives no such error guarantee for the bisection.

## 3. Uniform random endpoints

For an alternative with no auxiliary primes, take a uniform integer $0\le T<N$ and write $Z(T)=1-2\log A_N(T)/\log N$. Since $N/m_i$ is odd, the mean of the sign $(-1)^{\lfloor T/m_i\rfloor}$ is $m_i/N$. For two odd divisors $m,n$ of $N$, the correlation of their signs is exactly $\gcd(m,n)^2/(mn)$. Indeed the product equals $(-1)^{[T]_m+[T]_n}$. Given $T\bmod g$ for $g=\gcd(m,n)$, the two remaining indices run independently through intervals of odd lengths $m/g,n/g$ by CRT, and the common parity cancels. Thus all the cross terms are positive. With small primes removed, $\mathbb E Z\le1/H$ and $\mathbb E Z^2\ge1/b$. The same argument gives at least the preceding fraction of robust witnesses on the full interval.

## 4. Numerical checks and a failed simpler grid

[The census](majority-crossing.csv) used every odd integer through 8,191 with at least two distinct prime factors, even when a preliminary trial division would have finished. Direct alternating multiplication and division matched (1) at all 12,780,446 endpoints across 3,030 inputs. Of these inputs 737 had repeated primes. There were 5,809,365 positive positions. For the experiments we tried odd prime denominators in increasing order beginning at three, omitting prime divisors of the input. All 3,030 bisections yielded verified proper gcds, using 29,729 midpoint bits in total. The largest first successful denominator was 17. This is an experimental maximum, with no constant bound inferred.

The simpler list $\lfloor N/2^j\rfloor$ for positive $j$ missed ten inputs. The first is $845=5\cdot13^2$. At $T=\lfloor845/3\rfloor=281$ the product is 169. Bisection finds a change at 215, whose gcd is 5. The first squarefree miss is $3445=5\cdot13\cdot53$. Thus repeated factors alone do not explain the failure of the simpler grid.

The direct scans use the unfactored integer. The local prime powers serve only as a check. The long alternating product, or a way to obtain a stable comparison without traversing it, remains the missing computation. The polynomial result is a reduction in both directions.
