# Locating the largest reciprocal from short, rounded positive moments

Research derivation • 14 December 2026

A small number of observations can identify the least prime or the least full prime power even when a positive series includes many other terms. The device is an inequality for a quadratic form. The proof constructs a polynomial using the unknown numbers. The algorithm tests positivity over **all** coefficient vectors by elimination, so it never constructs that polynomial.

This note proves a stability theorem and applies it to two ordinary sums. [Note 87](87-log-powers.md) applies the same proof to a logarithmic difference of divisor sums on powers. In every case the cost of obtaining the measurements is separate from the decoding cost.

## 1. A positive series with a constrained leading part

Let $N\ge3$ be odd, with bit length $b$. Use any integer $w\le b$ bounding the number of distinct primes in $N$, for example the largest integer with $(w+1)!\le N$. The latter is $O(b/\log(b+1))$ by the product of the largest half of the factorial. At a decoding stage let $M>1$ divide $N$. Suppose we have positive moments
$$
                     s_j=\sum_{t\in\mathcal D} a_t t^{-j},
                         \qquad 6\le j\le4w+3 .                 \tag{1}
$$
There is a set $\mathcal R$ of at most $w$ distinct odd integers at least 3, with product at most $M$. Write $D=\min\mathcal R$. The support $\mathcal D$ consists of this set and possibly any other distinct integers at least $D^2$. A member of $\mathcal R$ above this cutoff is counted only once. The weights are positive. Use one of these hypotheses.

| Case | Weight bounds | $\nu$ |
|---|---|---:|
| A | $a_D\ge1$, all $a_t\le t$ | 8 |
| B | $a_D\ge 2/(3D)$, all $a_t\le1$ | 9 |

**Lemma.** Put $Q=2^{(\nu+1)b+7}$. Given rational approximations $\widetilde s_j$ of polynomial bit length with errors at most $2/Q$, one can recover $D$ in deterministic polynomial time. The errors may have arbitrary signs and may be correlated. The support may be infinite.

## 2. Algorithm

Set $m=2w-1$. For a positive integer $h\le M$, let
$$
       z_h=\frac12(1/h+1/(h+1)),\qquad
       A_h=(s_{7+i+j}-z_h s_{6+i+j})_{0\le i,j<m}.
$$
The largest index used is $4w+3$. Form $\widetilde A_h$ from the supplied approximations. Test positive definiteness of the real symmetric matrix
$$
                        (6m/Q)I-\widetilde A_h.                  \tag{2}
$$
Return $D\le h$ exactly when (2) **fails** to be positive definite. Use integer bisection from 1 through $M$. The number of tests is $O(b)$, and leading principal minors suffice by Sylvester's criterion. Clearing denominators and exact elimination have polynomial bit complexity by the determinant bound from row norms. The algorithm uses no numerical eigenvalue calculation.

## 3. Why the test can find an individual integer

For $P(X)=\sum_{i=0}^{m-1}u_i X^i$, the true quadratic form is
$$
           u^\top A_h u=\sum_{t\in\mathcal D}
                           a_t t^{-6}(1/t-z_h)P(1/t)^2.         \tag{3}
$$
When $h<D$, every term is nonpositive. Each matrix entry has error at most $4/Q$, hence the quadratic form error is at most $(4m/Q)\|u\|_2^2$. The penalty in (2) makes it strictly positive definite in this case.

When $h\ge D$, the following polynomial will have a useful positive margin:
$$
                   P(X)=\prod_{\substack{r\in\mathcal R\\r>D}} X(X-1/r).
$$
Its degree is at most $2w-2$. Its roots cancel all the other listed integers. For $t\ge D^2$, the ratio of the absolute values of a single factor at $1/t$ and at $1/D$ is
$$
                     \frac{D^2|r-t|}{t^2(r-D)}\le1.
$$
If $r\le t$ use $D^2\le t$ and $r-D\ge1$. If $r>t$ use $r-t\le r-D$. Thus on the remaining tail $|P(1/t)|\le |P(1/D)|$. The extra factors $X$ are essential to this estimate for clustered integers.

Also the sum of absolute coefficients of each factor divided by its absolute value at $1/D$ is
$$
                D^2(r+1)/(r-D)\le D^3 ,
$$
since $r\ge D+2$ and $D\ge3$. For $k=|\mathcal R|-1$, submultiplicativity gives $\|u\|_2\le D^{3k}|P(1/D)|$. This step controls how much input precision the cancellation needs.

The minimum positive gap is $1/D-z_D=1/(2D(D+1))$. Normalize (3) by $P(1/D)^2$. In case A the first term is at least $3D^{-8}/8$. The magnitude of all negative contributions is at most
$$
             D^{-1}\sum_{t\ge D^2}t^{-5}
                \le D^{-1}(D^{-10}+D^{-8}/4)
                < D^{-9}/2 .
$$
In case B the first term is at least $D^{-9}/4$. The negative contributions have magnitude at most
$$
             D^{-1}\sum_{t\ge D^2} t^{-6}
                \le D^{-1}(D^{-12}+D^{-10}/5)
                < D^{-11}/3 .
$$
In both cases the normalized margin exceeds $D^{-\nu}/6$. It follows that
$$
             \frac{u^\top A_h u}{\|u\|_2^2}>
                    \frac1{6D^{6k+\nu}}\ \ge\ \frac1{6N^\nu}.
$$
Indeed $D^{k+1}\le\prod_{r\in\mathcal R}r\le N$ and $\nu\ge6$. Finally $10m/Q<1/(6N^\nu)$ since $m\le2b$, $b<2^b$ and $N<2^b$. Even after the measurement error and penalty, (2) has a negative direction. This proves the lemma. In particular no assumed separation between consecutive unknown primes is needed beyond their being distinct odd integers.

## 4. Two applications to the original integer

Take $\mathcal R$ to be the distinct prime divisors of the current $M$, and $\mathcal D$ all its divisors above one. Each additional divisor is at least $D^2$. Two choices for $1+s_j$ are
$$
   F_j(M)=\frac{\sum_{x=0}^{M-1}\gcd(x,M)^j}{M^j}
           =\sum_{t\mid M}\varphi(t)t^{-j},\qquad
   A_j(M)=\frac{\sigma_j(M)}{M^j}=\sum_{t\mid M}t^{-j}.           \tag{4}
$$
Here $\sigma_j$ sums the $j$th powers of all positive divisors. The first equality with the totient groups positions according to $t=M/\gcd(x,M)$. Both are case A. Either set of normalized values on $N$ alone, to absolute error $1/Q$, suffices. After recovering the least prime, remove all its copies from $M$. For every $j$ divide the original observation by the exact factor for the already removed part $N/M$ using (4). These factors are at least one, so the errors do not increase. Rounding to the nearest multiple of $1/Q$ still leaves error below $2/Q$. Repeat until 1. The single original list of measurements suffices. Powers of two in a general input can be handled separately.

This version uses ordinary leading precision. [Note 24](24-divisor-moments.md) uses trailing binary digits, a different computational interface. For historical context see [Bach, Miller and Shallit on divisor sums and randomized factoring](https://www.cs.cmu.edu/~glmiller/Publications/Papers/SumsofDivisorsPerfectNumbersandFactoring.pdf). The simultaneous, rounded, deterministic reconstruction above is proved directly.

## 5. The same observations as quadratic counts

For independent uniform residues $x_i,y_i$ modulo $N$,
$$
       F_j(N)=N\,\Pr\left[\sum_{i=1}^j x_i y_i=0\bmod N\right].
$$
Insert the identity $[u=0\bmod N]=N^{-1}\sum_{a\bmod N}\exp(2\pi i au/N)$. For each pair the expectation of the exponential is $\gcd(a,N)/N$ by summing over $y_i$ first. Independence gives the result. On odd $N$ one may replace each product by a difference of two squares because $(x,y)\mapsto(x-y,x+y)$ is bijective. This formulation involves no trial factors, filtered positions or special coefficients. It still asks for exponentially small absolute errors in $b$.

There is also a counting interpretation for a linear permutation. Apply $(x,y)\mapsto(x+y,y)$ simultaneously on $j$ independent pairs. The number of fixed points of its $a$th power is $(N\gcd(a,N))^j$. Averaging over $a$ gives the number of orbits, since each orbit contributes one to this average. The result is $N^{2j-1}F_j(N)$, exactly the raw number of quadratic solutions.

## 6. Checks and limitations

The [small scan](hankel-small.csv) used every odd input from 3 through 1023 for each function in (4), with 7,474 directly evaluated moments per function. Three rounding patterns gave 1,533 full factorizations per function. The [larger cases](hankel-large.csv) used supplied factors to form the initial observations, including a product with 512 divisors and a 65-bit product of four close primes. Two perturbed recoveries per function were checked on each. The [congruence test](bilinear-counts.csv) formed product and difference-of-squares distributions directly, then convolved them, on 50 odd inputs through 101. All 698 counts matched the identity above.

The lemma addresses information content and stability. A direct loop for $F_j$ costs $N$ positions. A direct sum for $A_j$ requires finding divisors. None of these checks yields a polynomial-time algorithm for generating the observations.

## 7. End-to-end check on the original binomial problem

A separate [all-pairs test](hankel-original.csv) removed powers of two from each $2\le N\le4095$, computed the first family in (4) by direct gcds without supplied odd factors, and decoded the rounded values. With those recovered primes it used the local floor formula, keeping the original bit length and indices. The exact gcd agreed with direct integer binomials on all 274,430 unordered pairs with repetition, with 77,401 yes answers. The integer coefficients were formed only for comparison. The observation step visited 74,964,058 positions across 35,122 sums, so its exponential dependence on the input length is present even though every result was correct.

For odd inputs from 3 through 13 a second calculation enumerated divisor pairs through the integer square root of each required power and ran [the rational-ratio decoder](89-ratio-powers.md). This checked 34 raw ordinary divisor sums without using the original factorization to generate them. The factor lists agreed. This control has a much larger scan cost and is deliberately small.
