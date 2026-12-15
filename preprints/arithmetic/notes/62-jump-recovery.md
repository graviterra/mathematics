# Recovering a divisor from one fixed bit of products

Research derivation • 14 December 2026

For odd $N>1$ of bit length $b$ choose **one fixed position** $w=2b+16$ and $Q=2^w$. For an integer $a$ from 0 through $Q$, use the bit

$$
                 f_a(x)=\lfloor ax/Q\rfloor\bmod 2.
$$

Equivalently this tests $[ax]_{2Q}\ge Q$. The threshold and position do not change when $a$ changes. There is no additive shift.

Here are two different questions, each with a one-bit answer.

* $P_N(a)$ is the parity of $f_a(x)$ summed over all $1\le x<N$ with $\gcd(x,N)>1$.
* For a unit $r\bmod N$, $Z_{N,r}(a)$ is the parity over all $1\le x<N$ with Jacobi symbol $(r/\gcd(x,N))=-1$.

**Theorem.** For *every* odd composite, either kind of query suffices to find a proper divisor with $O(b)$ expected queries and polynomial expected classical bit work outside the queries. The second kind is also computable in deterministic polynomial time from a factorization, for unrestricted prime multiplicities. Therefore this weighted parity and integer factorization are equivalent under expected polynomial-time reductions. A deterministic efficient algorithm for the weighted parity would give an expected polynomial-time algorithm for every requested binomial decision. The parity algorithm itself is missing.

The count $P$ can equally be replaced by the parity over coprime integers. Subtract the unrestricted floor sum by the Euclidean recursion in [note 59](59-gauss-lift.md). Unlike the semiprime lifting theorem there, these two experiments require changing only a multiplier during the search, and they cover any number of prime factors.

## 1. Background and the new question

[Thorup's sampling theorem](https://doi.org/10.1137/16M1059461) gives a probability of at least $1/8$ of a nonzero sample sum for arbitrary nonzero assignments on machine words. It uses a random odd multiplier and an independent random threshold. In our case that construction would allow bisection of the threshold until a singleton is located.

Here the threshold is fixed. Bisection changes the **multiplier**, so there is no fixed permutation whose sampled subset is being narrowed. A change of parity then locates a rational number. Its denominator can be smaller than the nonunit and can even be coprime to $N$. The following spacing argument addresses this problem directly. No historical priority is claimed for the resulting variant.

## 2. Jumps of an exact step function

For any finite set $S$ of positive integers less than $N$, put

$$
            B_S(t)=\sum_{x\in S}\lfloor tx\rfloor\bmod 2,\qquad
            W_S=\sum_{x\in S} x .
$$

A single summand jumps precisely at $j/x$ for $1\le j\le x$ on $(0,1]$. If $x>N/2$, each of its $\varphi(x)$ interior reduced fractions is unique among all these grids. Any other denominator supporting the same reduced fraction would have to be a multiple of $x$. Thus there is a single flip there whenever $x\in S$.

For two denominators $x,y$ the number of ordered grid pairs at **nonzero** distance at most $\delta$ is at most $2\delta xy$. In fact $jy-lx$ is a nonzero multiple of $g=\gcd(x,y)$ with absolute value at most $\delta xy$. For each multiple there are at most $g$ solutions with $1\le j\le x,1\le l\le y$, since the $j$ values differ by $x/g$. Summing gives at most $2\delta W_S^2$ ordered close pairs, even counting multiple representations of the same neighboring point. This estimate does not require independent spacings.

## 3. There are enough large denominators even for the weighted question

Use the full set $S_0=\{1\le x<N:\gcd(x,N)>1\}$ to bound all possible interfering jumps. Write $U=|S_0|$, $W=W_{S_0}=NU/2$ by reflection, and $\alpha=\sum_{p\mid N}1/p$ over distinct primes. The set contains at least two elements since $N$ is composite and odd.

At least $U/2$ of these nonunits have nonsquare gcd with $N$. To see this, include zero temporarily and partition by the least prime $p\mid N$ that divides the residue. Conditional on this choice, if $p^2\mid N$ the chance of an exact first power is $1-1/p$ by CRT. If $p^2\nmid N$ the exponent in the gcd is one automatically. Thus at least $2(U+1)/3-1\ge U/2$ remain after deleting zero. Reflection preserves the gcd, so the subset $S_1$ of these above $N/2$ has at least $U/4$ elements.

An elementary mean bound is

$$
                   \sum_{x\in S_0}\frac{x}{\varphi(x)}<25U.
$$

Indeed $\sum_{x\le Y}x/\varphi(x)\le Y\prod_p(1+1/(p(p-1)))\le eY$ by expanding the product over the primes of $x$. The final inequality follows from $\sum_{n\ge2}1/(n(n-1))=1$. The contribution from multiples of any odd $p$ is at most $3eN/(2p)$ since adjoining $p$ increases the ratio by at most $3/2$. On the other hand

$$
 U=N\left(1-\prod_{p\mid N}(1-1/p)\right)-1
 \ge N\frac{\alpha}{1+\alpha}-1.
$$

For $\alpha\le1$ use $N\alpha\ge3$ to obtain $U\ge N\alpha/6$. For $\alpha\ge1$ use $U\ge N/3$ since $N\ge9$. Together these give the mean bound.

Cauchy–Schwarz now gives

$$
 \sum_{x\in S_1}\varphi(x)
   \ge \frac{(\sum_{x\in S_1}\sqrt{x})^2}{\sum_{x\in S_1} x/\varphi(x)}
   \ \ge\ W/400.
$$

Take $\delta=1/(4096W)$ for the proof only. The algorithm need not know $W$. Remove every one of these reduced fractions within distance $\delta$ of another distinct grid point from **any** $x\in S_0$. At most $W/2048$ are removed by section 2. More than $W/512$ isolated reduced fractions survive.

Each survives in the unweighted question. In the weighted question choose $r$ uniformly among units modulo $N$. For any one of these denominators the character $r\mapsto(r/\gcd(x,N))$ is nontrivial, since some prime has odd exponent. It takes the negative sign with probability $1/2$ by CRT. We need no independence between different denominators.

## 4. Locate a denominator without knowing its size

Sample $a$ uniformly from $0,\ldots,Q-1$. A sufficient event is that $a/Q$ lies strictly to the left of a surviving active fraction at distance less than $\delta/2$. These left intervals are disjoint and contained in $(0,1)$ since every first positive jump is at least $1/N$ from zero. Each contains at least $Q\delta/4$ starting points because $Q\delta>32$. Thus the chance of the event, even including the random character in the weighted version, is at least

$$
            \frac{W}{512}\cdot\frac12\cdot\frac{\delta}{4}=2^{-24}.
$$

This deliberately loose absolute constant is independent of $N$.

1. Read the bit at $a$. Check $a+1,a+2,a+4,\ldots$, capping at $Q$, until the first different answer. If none is found, start a fresh trial.
2. Bisect between $a$ and that endpoint, always keeping endpoints with unequal answers, until the endpoints are consecutive integers $l,l+1$.
3. Find a reduced fraction $j/d$ with $1\le d<N$ in $(l/Q,(l+1)/Q]$. Compute $\gcd(N,d)$ and accept only a proper divisor. On failure start a fresh trial.

On the sufficient event the first endpoint at or beyond the selected jump is less than $\delta$ from the start, so the interval has exactly that one jump. In other trials the bit can change many times before an endpoint differs. Bisection remains sound because unequal bits imply at least one jump. Two distinct reduced fractions of denominator below $N$ differ by more than $1/N^2$, so the final interval has exactly one. It can be found by the Euclidean continued fraction algorithm on its midpoint. The distance is at most $1/(2Q)<1/(2d^2)$, so [Legendre's approximation theorem](https://www.maths.ed.ac.uk/~v1ranick/papers/khrushchev.pdf#page=48) ensures it occurs among the convergents. Test the interval inequalities explicitly.

On the sufficient event $d=x$ and is a proper nonunit. The method uses $O(b)$ bit queries per trial. A unit $r$ can be sampled by gcd rejection, or one can return a proper factor immediately on a nontrivial gcd. Even pure rejection has polynomial expected cost since $\varphi(N)/N\ge1/(1+\omega(N))$ by ordering the distinct primes.

Use deterministic [primality testing](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/primality_journal.pdf), remove twos and recurse on proper factors. Splits need not be coprime. The number of internal nodes is at most $b-1$. The returned prime list supplies all input decisions via [note 01](01-signatures.md). No estimate for the cost of a parity query was used in the oracle count.

## 5. Why the weighted version has an efficient converse

Given the factorization, write $\lambda_p(r)=[(r/p)=-1]$. For every $x$,

$$
  [(r/\gcd(x,N))=-1]=
       \sum_{p^e\parallel N}\lambda_p(r)\sum_{h=1}^e[p^h\mid x]\pmod2 .
$$

The selection weight adds contributions from the prime powers rather than taking a union. Consequently

$$
 Z_{N,r}(a)=
   \sum_{p^e\parallel N}\lambda_p(r)
       \sum_{h=1}^e\sum_{y=0}^{N/p^h-1}
             \left\lfloor\frac{a p^h y}{Q}\right\rfloor\pmod2.
$$

There are at most $b$ ordinary Euclidean floor sums. This handles repeated primes without enumerating squarefree divisors. For $P_N$ the straightforward inclusion-exclusion expression may have exponentially many terms. We make no polynomial converse claim for that version on unrestricted moduli.

## 6. A general observation on sampling by one fixed bit

The spacing argument also applies to any nonempty $S\subseteq[1,N)$, apart from the trivial singleton at 1 when sampling only below slope one. For $S$ containing an element greater than one, let $D$ be the set of elements maximal under divisibility. Every $x\in S$ divides at least one $d\in D$. The reduced fractions of each such $d$ are unique on the union of grids. By the sum of divisors bound,

$$
 W_S\le\sum_{d\in D}\sum_{x\mid d}x
 \le\sum_{d\in D}d\frac d{\varphi(d)}
 \le (b+1)^2 \sum_{d\in D}\varphi(d).
$$

The last step uses $d/\varphi(d)\le1+\omega(d)\le b+1$. With $\delta'=1/(4(b+1)^2W_S)$, at least $W_S/(2(b+1)^2)$ such jumps have no other grid point within $\delta'$. On one side of each such jump $B_S$ equals one over an interval of length $\delta'/2$, and all selected intervals are disjoint. Both sides lie inside $[0,1]$. For a uniform real slope in $[0,1)$ the probability of a one is therefore at least $1/(16(b+1)^4)$. A dyadic grid of size at least $16(b+1)^2N^2$ gives at least half that bound. This argument is for binary weights. The sharper absolute constant in sections 3–4 uses the arithmetic structure of nonunits.

## 7. Evidence and limit

[Direct recovery](jump-recovery.csv) checked every $2\le N\le1023$ and all 47,102 unordered index pairs, including equal indices. There were 13,469 yes answers. Recursive splitting cached across inputs required 340 odd composite splits, 537 trials with unit $r$ and 23,376 parity evaluations. A literal gcd and Jacobi scan agreed with the factor-supplied formula on every query. The trials included 136 empty selections and 53 recovered denominators that were unusable. Every final decision matched a direct small binomial product. Deterministic hash-derived test samples do not certify the probability bound.

The [coarse evaluation](63-grid-reciprocity.md) computes related parities on a special grid. The fine-grid evaluator in this theorem is still missing. Sampling, searching for a change and converting a change to a divisor all have polynomial cost outside that evaluation. Scanning $x$ in (1) of note 59 or in the present definitions remains exponential in bit length.
