# Fewer and shorter deterministic abundance queries

Research derivation • 14 December 2026

Let $\mathrm{Ab}(n)=[\sigma(n)>2n]$. This is one bit, with strict inequality. Write $b$ for the binary length of the input $N$.

**Theorem.** Complete integer factorization reduces deterministically to
$$
                   O\!\left(\frac{b^2}{\log(b+1)}\right)
$$
adaptive calls to $\mathrm{Ab}$, each on an integer of $O(b^2)$ bits, with polynomial-time work outside the calls. Thus the same calls suffice to decide every original dyadic binomial query on $N$. The bits are genuine oracle inputs to this theorem. No polynomial-time algorithm for computing them is assumed as an established fact.

The main ingredients are [the positive moment reconstruction](87-log-powers.md) and the supply of correction primes in Joseph M. Shunia, [Deterministic integer factorization from abundance decisions, section 2](https://arxiv.org/pdf/2611.34242#page=4). Shunia's [Corollary 5.1](https://arxiv.org/pdf/2611.34242#page=14) gives deterministic bounds $O(b^4/(\log b)^3)$ calls and $O(b^6/(\log b)^4)$ bits per argument. The preprint also gives a separate randomized reduction. The comparison here is only to the deterministic bounds. The improvements follow from measuring abundancy to a fixed absolute precision at smaller powers and using a finite decrement at each correction.

## 1. A list of precise decrements

Use
$$
 L=10b+16,\quad \eta=2^{-L},\quad
 T=2^{\lceil\log_2 L\rceil},\quad
 H=2^{\lceil\log_2((L+2)^8)\rceil},\quad U=2H^2 .
$$
Take levels $d_i=T^{-1}(2/3)^i$ from $i=0$ through the first $d_i\le\eta$. There are $O(b)$ levels. For each level take a distinct prime $p$ and integer $k\ge1$ satisfying
$$
        (7/8)d_i\le p^{-k}\le d_i,\qquad
        S\le p\le2S^2,\quad
        S=\begin{cases} T&d_i\ge1/H,\\H&d_i<1/H.\end{cases}     \tag{1}
$$
This is [Shunia's Lemma 2.3](https://arxiv.org/pdf/2611.34242#page=5) with $x=2^L$, scale constant one and the final list shortened by stopping at $\eta$. Its prime supply uses the Baker–Harman–Pintz short-interval theorem. The early scale uses $O(\log L)$ primes and the later scale $O(L)$ primes. One can test the inequalities by integer powers after sieving through $U$, a polynomial in $b$. This invocation is for all sufficiently large $b$, with a uniform treatment of the finite remainder below.

For these primes start with the actual integer $\prod p^k$. Lowering the exponent of one reserved prime from $k$ to $k-1$ multiplies its abundancy by
$$
           \frac{I(p^{k-1})}{I(p^k)}=
           \frac{p(p^k-1)}{p^{k+1}-1}=1-y,\qquad
           y=\frac{p-1}{p^{k+1}-1}.
$$
Since $(1-1/p)p^{-k}\le y\le p^{-k}$ and $T\ge8$, this gives
$$
                         (3/4)d_i\le y\le d_i .                 \tag{2}
$$
Every choice changes a **finite integer exponent by one**. No infinite Euler factor is used in a query.

## 2. Initial multiplier and size

Let $R_0=\prod I(p^k)$ for the reserved primes. Its logarithm is $O((\log L)/T+L/H)$, so $R_0<2$ for large $b$. Adjoin additional unreserved primes to the first power in increasing order through the interval $[T,2T^2]$ until the product first reaches two. The required crossing follows from the same Mertens estimate as [Shunia, equation (2.13)](https://arxiv.org/pdf/2611.34242#page=5), which gives
$$
        \prod_{T\le r\le 2T^2,\ r\ {\rm prime}}(1+1/r)
                    =2+\frac{\log 2+o(1)}{\log T}>2 .
$$
Every reserved prime in this interval already contributes at least $1+1/p$. Thus the known multiplier $m_0$ satisfies
$$
                         2\le I(m_0)<2(1+1/T).                 \tag{3}
$$
Each reserved prime power is at most $8/(7d_i)<2/\eta$ by the stopping rule. There are $O(b)$ of them, each using $O(b)$ bits. The other primes contribute $O(T^2)$ bits by the elementary upper bound on the primorial in [note 85](85-window-zeros.md). Consequently $m_0$ has $O(b^2)$ bits, as does every divisor of it.

Remove all primes through $U$ from $N$ by trial division. For residual $M>1$ we have $\gcd(M,m_0)=1$ and
$$
           1\le I(M^j)\le(1+1/U)^b\le1+1/(2T)
$$
for every positive $j$ and all sufficiently large $b$. If only 1 remains, the factorization is complete. Check every needed condition, including (1)–(3) and the rational upper bound for $I(M^j)$. If construction or a bound fails, factor by trial division. The supply and size estimates imply such failures are confined to a finite initial range, so this uniform algorithm has the stated asymptotic cost. This is an existence bound with potentially large constants.

## 3. Measuring an unknown abundancy directly

For a required power $j$ of the residual put $A=I(M^j)$ and initialize $m=m_0$. At each successive level with prime $p$, submit the single question
$$
                                \mathrm{Ab}(M^j m/p).
$$
On yes replace $m$ by $m/p$. On no leave it unchanged. In particular an exact equality to two does not cause a decrement. This is implementable with a single integer argument per question.

Track the unknown relative excess $\delta=1-2/(A I(m))$. It is initially nonnegative and at most $3/(2T)$ by (3) and the bound on $A$. Indeed $1-(1+x)^{-1}(1+y)^{-1}\le x+y$ for nonnegative $x,y$. At a level $d$ assume $0\le\delta\le 3d/2$. A no answer means $\delta\le y\le d$. A yes answer means $\delta>y$ and the new excess is
$$
                    (\delta-y)/(1-y)\le (3d/4)/(1-d)\le d .
$$
This proves the induction since the next level is $2d/3$. After the last level $0\le\delta\le\eta$. Hence the returned rational $2/I(m)$ differs from $A$ by $A\delta\le 2\eta$, below the error allowed in [note 87](87-log-powers.md). No binary search over an exponentially large exact divisor sum is needed.

Apply this measurement separately to each exponent $6,\ldots,4w_M+4$, resetting the multiplier every time. There are $O(b/\log(b+1))$ powers. Each takes $O(b)$ queries. Every queried integer has at most the bit length of $m_0$ plus $O(b^2/\log(b+1))$ bits for the power. The original $b$ used in $L$ only strengthens the precision requirement if the residual is smaller. Finish with the algorithm of note 87 and restore the stripped factors.

## 4. Tests of the decision loop

The [simulation table](abundance-bit.csv) exercises six inputs from 10 to 40 bits, including a square, a product of three primes and a repeated factor together with another prime. It uses 226 powers and 118,470 adaptive yes/no answers, of which 23,833 were yes. All six full factorizations were recovered. Every simulated comparison was certified by rational interval bounds. The generator supplied the true abundancy of the hidden power from its prime factors. The decoder took only the decisions and its own multiplier data.

For tractability, the finite runs used a smaller verified prime list and base multiplier than the asymptotic construction. They checked the actual decrement inequalities, initial crossing, coprimality and a bound on the unknown input's abundancy by a short trial-division certificate. The largest initial multiplier had 148,224 bits. The point of the runs is exact testing of the decision and recovery mechanism. They do not check the analytic prime supply theorem or provide a practical method for evaluating $\mathrm{Ab}$ on unfactored inputs. See [the replay guide](REPLAY.md) for the finite choices and directed rounding.
