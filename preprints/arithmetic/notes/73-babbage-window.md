# The first failure and the full interval after it

Research derivation • 14 December 2026

Write $B_n(k)=\binom{n+k}{k}$ for $n\ge1$ and $k\ge0$. We want to distinguish primes dividing the same integer without materializing exponentially large binomial coefficients. There is a precise connection between the first dyadic central coefficient sharing a factor with $n$ and the first failure of Babbage's congruences.

[Jonathan Sondow, Extending Babbage's (Non-)Primality Tests, Theorems 2–3 and Problems 1–2](https://arxiv.org/pdf/1812.07650#page=3) gives the least-prime-factor test and poses two questions. [Romeo Meštrović's extension](https://www.sav.sk/index.php?doc=journal-list&journal_article_no=9668&lang=en&part=article_response_page) uses a second modulus. The formulas below answer both questions as phrased in that paper. They are short deductions from the product for $B_n(k)$. Priority, including possible earlier solutions, has not been established.

## 1. Arbitrary modulus and simultaneous first failures

Fix a test modulus $m>1$. If $m\nmid n$ then $B_n(1)=1+n$ fails immediately. Otherwise put
$$
 h_p=p^{\nu_p(n)-\nu_p(m)+1}\quad(p\mid m),\qquad
 H=\min_{p\mid m}h_p.
$$
All sums and products indexed by $p$ below use distinct primes. Then for **every** $0\le k<2H$,
$$
 \boxed{B_n(k)-1\equiv\sum_{\substack{p\mid m\\h_p\le k}} n/h_p\pmod m,\qquad
 \frac{m}{\gcd(m,B_n(k)-1)}=\prod_{\substack{p\mid m\\h_p\le k}}p.} \tag{1}
$$

Indeed fix $p^f\parallel m$ and write $p^e\parallel n$. In
$$
                   B_n(k)=\prod_{j=1}^k (1+n/j)
$$
all denominators can be treated locally by cancelling powers of $p$. Unless $h_p\mid j$, the quantity $n/j$ has valuation at least $f$. Since $k<2H\le 2h_p$, the only exception possible is $j=h_p$. In that event $n/h_p$ has valuation exactly $f-1$. For any other prime $r\mid m$ the summand $n/h_r$ is divisible by $p^f$. This proves both claims by CRT. No quotient with a noninvertible denominator is used modulo $m$.

In particular the first failure is at $k=H$. Only one prime can attain this minimum because the $h_p$ are powers of different primes. The result also determines the exact residue for every simultaneous crossing up to $2H-1$. At $2H$ it can fail. For $n=m=3$, $B_3(6)=84$ whereas $1+3/3=2$ modulo 3.

* Taking $m=n>1$ gives Sondow's least-prime-factor test with the residue at equality.
* For $n>1$ all $0\le k<n$ pass precisely when $m$ is prime and $n$ is a power of $m$. Indeed $m\mid n$ is necessary, each $h_p$ divides $n$, and $H\ge n$ forces all $h_p=n$. This implies a unique prime and $\nu_p(m)=1$. The converse follows from (1). Thus the same first-failure formula contains Meštrović's result, as requested in Problem 1.

Example with a genuine change of modulus and two crossings. For $n=60$, $m=30$ the three values are $h_2=4$, $h_3=3$, $h_5=5$. At $k=3,4,5$ the residues of $B_{60}(k)-1$ modulo 30 are respectively $20,5,17$. The three gcd quotients are $3,6,30$.

## 2. Prime-power divisors

If $p^a\mid n$ with $a\ge1$ and $e=\nu_p(n)$, the same local proof gives
$$
  B_n(k)-1\equiv n/p^a \pmod {p^{e-a+1}},
  \qquad \nu_p(B_n(k)-1)=e-a
  \qquad(p^a\le k<2p^a).                                      \tag{2}
$$
Equivalently apply (1) with $m=p^{e-a+1}$. In particular $B_n(p^a)$ cannot be 1 modulo $n$, including when $p^{a+1}\mid n$. This answers Problem 2 affirmatively in its extension formulation. The corresponding question about the existence of a prime power in [OEIS A290041](https://oeis.org/A290041) has a negative answer. [Note 74](74-babbage-classes.md) treats general composite indices, including the separate question about six.

## 3. The original dyadic coefficients

Let $n$ be odd and greater than one, $p_0$ its least prime divisor. For $K=2^i<2p_0$ the denominators in the upper-half product for $C_i=\binom K{K/2}$ are units modulo $n$. Each prime of $n$ at most $K$ occurs exactly once in the numerator, with no second power. Consequently
$$
 \boxed{\gcd(n,C_i)= n/\gcd(n,B_n(K)-1)}.                       \tag{3}
$$
The first dyadic $K$ reaching $p_0$ is still in the valid interval. Before it both sides are one. The bridge concerns the gcd. The original query is the divisibility bit $[n\mid C_i C_j]$, which by itself need not give a gcd.

At this first crossing on $n=pq$, $p<q$, the residue of $B_n(K)-1$ modulo $n$ is either $q$ or $p+q$. The gcd splits the first case. In the second, $p+q<pq$ and the quadratic with this sum and product recovers both primes. A single crossing residue suffices after locating the index. The [related central-binomial coprimality argument in §2.3 of Arithmetic Information](https://srfp311t1.com/arithmetic_information) uses a variable central index and bisection of the first bracket. That online manuscript is included as a comparison, without relying on its other claims.

For general $n$, (1) recovers the product of the crossed primes even when some occur with higher multiplicity. [Note 75](75-babbage-recovery.md) separates primes in the same interval by two different procedures. Obtaining the samples at large $K$ remains the computational issue. The bound for the first crossing is essential. For $n=15$, $K=8$, $\gcd(15,C_3)=5$ while $B_{15}(8)=490314$ gives $15/\gcd(15,490313)=15$.

## 4. Checks

The [window table](babbage-window.csv) covers $2\le n\le2047$. There were 133,191 pairs $(n,m)$ including 13,878 with $m\mid n$. All 1,220,276 tests of (1) passed, including 7,233 with at least two simultaneous contributions. All 6,114 prime-power divisors passed (2) at equality. Of those, 1,547 were strictly below the corresponding full prime power. The wider local intervals gave 582,774 checks. These are finite exact integer tests, with the ranges and recurrence in [the replay instructions](REPLAY.md).
