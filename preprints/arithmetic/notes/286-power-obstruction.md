# A limit on polynomial exponent searches on ordinary prime pairs

Research derivation and finite checks • 15 December 2026

The successful examples of [note 284](284-quadratic-powers.md) have unusually short relations. Here is a quantitative obstruction that applies to polynomially many proposed relations, including all the pairs in polynomial-size power lists. The argument is about **how the exponents depend on the input**. It is not a lower bound on general factoring.

## 1. Fixing the other prime

Choose distinct primes $p,q$ uniformly as an ordered pair from $[X,2X]$, put $N=pq$ and $b=\lceil\log_2(2X)\rceil$. A test uses a nonzero integer polynomial $F$ fixed for that size, of degree and coefficient bit lengths polynomial in $b$. Its exponent difference on the input is $F(N)$. The key fact is
$$
                  F(pq)=F(q)\pmod {p-1}.
$$
For fixed $q$ all the possible primes $p$ face **one integer** $F(q)$. Even if the algorithm never constructs that integer, its number of prime divisors is limited.

Fix a constant $C\ge1$ with $\log_2(2+|F(q)|)\le O(b^C)$ throughout the range. Use ordinary nonzero integer bases $a$ fixed for the size, $|a|>1$, of polynomial bit length. The following bounds apply also to the union over polynomially many such tests with these uniform bounds, and to the same event at either prime.
$$
\begin{array}{ll}
 \Pr[p-1\mid F(N)] &\le X^{-1/C+o(1)},\\
 \Pr[a^{F(N)}=1\bmod p\ \text{for a uniform unit }a]
                   &\le X^{-1/C+o(1)},\\
 \Pr[a^{F(N)}=1\bmod p\ \text{for a fixed unit base }a]
                   &\le X^{-1/(2C+1)+o(1)} .
\end{array}                                                        \tag{1}
$$
For the second line sample a unit uniformly modulo $N$, independently of the fixed test description. The same base may be reused across the list. A polynomial base $A(N)$ in the last line reduces to its constant $A(0)$ modulo $p$. We require $|A(0)|>1$. Primes dividing a nonzero constant of polynomial bit length are a negligible exception. Bases identically zero or of order at most two are excluded from the collision statement. Negative powers use inverses. When $C=1$, the first two bounds mean at most $X^{-1+o(1)}$.

The number of candidate primes is $\asymp X/\log X$ by the [prime number theorem](https://dlmf.nist.gov/27.12). At most $\deg F$ candidate values of $q$ have $F(q)=0$. Their probability is $X^{-1+o(1)}$. From now on put $D=|F(q)|>0$.

## 2. How many divisors can matter?

For every fixed $0<\lambda<1/C$,
$$
         \sum_{d\mid D}d^{-(1-\lambda)}
             \le\prod_{r\mid D,\ r\text{ prime}}
                         (1-r^{-(1-\lambda)})^{-1}=X^{o(1)}.       \tag{2}
$$
There are $O(b^C)$ distinct primes. Bounding the $j$th one below by $j+1$, the log of the product is $O_\lambda(b^{C\lambda})=o(b)$. Hence the number of divisors up to $Y$ is at most $Y^{1-\lambda}X^{o(1)}$. The implied estimate is uniform in $D$. This is a positive-term bound, with no assumption about the smoothness of shifted primes.

There are at most that many candidates for $p-1$ at $Y=2X$. This proves the first line of (1) by taking $\lambda$ arbitrarily close to $1/C$. For a uniform base the exact conditional success probability is $\gcd(p-1,D)/(p-1)$. Bound
$$
 \sum_{m\le2X}\gcd(m,D)
       \le \sum_{d\mid D,\ d\le 2X} d\lfloor 2X/d\rfloor
       \le 2X\#\{d\mid D:d\le 2X\}.
$$
Dividing by the number of primes and by $X-1$ proves the second line.

## 3. The base may have small order

For a fixed base split at $U=X^\theta$. Every prime at which the order is at most $U$ divides
$$
                      \prod_{1\le k\le U}(a^k-1).
$$
The product is nonzero and the bit length is $O(U^2\log(2+|a|))$. Thus these primes have probability at most $X^{2\theta-1+o(1)}$. Larger orders in a successful test are divisors $d>U$ of $D$ with $p=1\bmod d$. For $d\le 2X$ the number of candidates per divisor is at most $O(X/d)$. Their total probability is bounded using
$$
                        \sum_{d\mid D,\ d>U}d^{-1}
                \le U^{-\lambda}\sum_{d\mid D}d^{-(1-\lambda)}.
$$
Choose $\theta=1/(2+\lambda)$, then let $\lambda$ approach $1/C$. This proves the last line. No smoothness or primitive-root hypothesis was used.

In particular, when $F(Z)=2(iZ^2-j)$ and $i,j$ range up to a fixed power of the bit length, $C=1$ suffices. The chance of even a single base-two collision at either factor is at most $X^{-1/3+o(1)}$. In [note 283](283-shifted-cover.md) the cost of checking the pairs can be compressed, but compression does not create collisions.

## 4. What the restriction allows

A decision tree may use these tests adaptively if all its possible tests belong to the stated list. The union bound still applies. If a selector can choose between $2^h$ such lists with uniform parameter bounds, the estimate increases by a factor at most $2^h$. In particular $h=o(b)$ bits of selection cannot remove the exponential loss. This is a bound on the total menu, not the number of bits inspected by a program. A program with many more possible descriptions lies outside the argument.

Rational polynomials that are integer-valued on the inputs are covered after clearing fixed denominators, provided the resulting bounds still hold. For example with fixed $k$ a binomial exponent $\binom{N}{k}$ can be multiplied by $k!$ to give an integer polynomial. If an order divides the original exponent it also divides the enlarged one. Polynomially growing $k$ also works at a changed $C$. A different example is $\lfloor N/m\rfloor$ for polynomial $m$, where multiplying by $m$ and including all polynomially many remainders gives the same obstruction. An exponent circuit with exponential degree, or with large instance-dependent coefficients, is not covered merely because it is short to evaluate. [Note 287](287-extension-orders.md) extends this result to growing field degree. [Note 288](288-square-remainder.md) investigates a nonpolynomial selector.

## 5. The comparison with fresh products

The [comparison table](quadratic-comparison.csv) covers 1,036 reproducible input draws. Two independently seeded starting integers of $w$ bits were advanced to primes with rejection for overflow or equality. This sampler is biased by prime gaps and tests the method rather than the uniform theorem. No quadratic condition was imposed. The power search at base 2 split 234 inputs, met a full tie on one and had 801 misses. Only 170 draws met the whole-group coverage condition at either prime. A fixed base can sometimes have smaller order.

Every one of the 396 draws with factor width at least 32 bits missed. These include four 256-bit prime pairs tested with the same $K=8192$ as the 515-bit constructed success and eight 128-bit pairs with $K=1024$. The local reference computation checked the existence of collisions independently by modular tables in the two prime fields. Every split was checked against the reference primes and all 31 exact plane identities. No claim about the statistical independence of separate repetitions or a sharp transition at 32 bits follows from this finite comparison.
