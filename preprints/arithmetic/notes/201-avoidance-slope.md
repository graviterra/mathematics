# Recovering a product of prime powers from the slope of an avoidance count

Research derivation • 15 December 2026

Suppose an integer polynomial $F$ has roots at exactly the prime factors of $N$ that we want to collect. We do not know those primes or their roots. Write
$$
 r_p=\#\{x\bmod p:F(x)=0\},\qquad H=\prod_{p^e\parallel N,\ r_p>0}p^e .
$$
For the monic period polynomial of [note 196](196-interval-masses.md), $H$ is exactly the public query's target $H_z$, even when some reduced conjugates coincide. This note gives three ways to obtain $H$ from counts of units. The shortest proof uses a gcd of counts. A second proof explains why the linear coefficient alone has the necessary information. Both work regardless of the number of factors and multiplicities.

**What is still expensive.** Each individual test uses only public inputs and a gcd. Computing the counts over a full residue system in polynomial time in the bit length remains open here. The finite calculations below actually evaluate these counts. They are slower than the interval method. No assumption on the distribution of primes enters the identities.

## 1. A single count can hide a prime

Take $F$ monic of positive degree $d$. Remove all prime divisors up to a specified polynomial threshold at least $d$ by trial division, handling their roots directly. In the following $N$ denotes the remaining input, $b$ its bit length, and $w$ any public bound for $\omega(N)$ with all prime divisors larger than $w$. Taking the original bit length as $w$ and including it in the preliminary threshold suffices. Return the empty product for $N=1$.

By the Chinese remainder theorem the number of units among the values of $F$ is
$$
 U_F(N)=\#\{0\le x<N:\gcd(F(x),N)=1\}
       =N\prod_{p\mid N}(1-r_p/p).
$$
This is a polynomial generalization of Euler's totient. Related multivariable counts and the antecedents due to Stevens and Schemmel are described by [Tóth](https://fq.math.ca/Scanned/27-2/toth.pdf). The local product follows immediately by counting lifts. Of $p^e$ arguments exactly $r_p p^{e-1}$ fail at $p$.

In lowest terms the denominator of $U_F(N)/N$ divides the product of the distinct hit primes. It contains the largest hit prime whenever there is one. Every numerator $q-r_q$ in the product over hits is strictly positive and smaller than that largest prime. A smaller prime may cancel.

Consequently set $D=N/\gcd(N,U_F(N))$. Replace $D$ by its saturation $\gcd(N,D^b)$ to collect maximal prime powers. Remove those from the input and repeat on the remainder until the denominator is one or the remainder is one. Each successful round removes at least one prime and never removes a miss. Re-evaluation at the new modulus is essential.

For $N=371$, the direction $(1,0,2)$ with the coordinates in note 196 gives
$$
 F(X)=X^5-X^4-180X^3-415X^2+3875X+2551 .
$$
There are four distinct roots both modulo 7 and modulo 53. The count is $3\cdot49=147$. Its reduced density is $21/53$, so only 53 is visible. The remaining modulus is 7 and the next count is 3. The [cancellation controls](avoidance-loss.csv) include a chain $7,29,59$ for $F=X$ in which the first count reveals only 59 and the second only 29.

## 2. One family of counts at the original modulus

For $0\le j\le w$ put $P_j(Y)=\prod_{i=0}^{j-1}(Y-i)$ with $P_0=1$. Define
$$
 C_j=\#\{(x,y)\bmod N:\gcd(N,F(x),P_j(y))=1\}.
$$
At a prime $p\mid N$ there are exactly $jr_p$ excluded pairs modulo $p$. It follows that $C_j=C(j)$ for the integer polynomial
$$
 C(T)=N^2\prod_{p\mid N}(1-Tr_p/p^2),\qquad \deg C\le w .
$$
Let $R=\prod_{p\mid N,\ r_p>0}p$. Then
$$
 \boxed{\displaystyle \gcd(C_0,C_1,\ldots,C_w)=N^2/R^2,\qquad
 H=\gcd(N,R^b).} \tag{1}
$$

**Proof by avoiding coincidences.** Remove the common factor $N^2/R^2$. At $j=0$ what remains is $R^2$, so only hit primes could divide the remaining gcd. Fix one of them, $p$. For every $j=1,\ldots,w$, the factor $p^2-jr_p$ is nonzero modulo $p$. Each other hit $q$ can make $q^2-jr_q$ vanish modulo $p$ for at most one $j$, because $0<r_q\le d<p$. There are at most $w-1$ such other primes. Thus some $j$ avoids every obstruction for that $p$. Different primes can use different successful indices. The gcd discards the obstructions without finding any of these indices individually.

**Proof by taking a derivative.** The linear coefficient is
$$
 C'(0)=-\sum_{p\mid N} r_p(N/p)^2 .
$$
At $p^e\parallel N$ every other term is divisible by $p^{2e}$. The term indexed by $p$ has valuation exactly $2e-2$ if $p$ is a hit. Thus $\gcd(N^2,C'(0))=N^2/R^2$ as well. Interpolation at $0,1,\ldots,w$ gives
$$
 w!C'(0)=\sum_{j=1}^w(-1)^{j-1}\binom wj\frac{w!}{j}(C_j-C_0).
$$
The factorial is a unit modulo $N$. Every count is divisible by $N^2/R^2$ and the combination attains exactly this gcd with $C_0=N^2$. For $371$ the two variable counts at $j=1,2$ are $126225$ and $114841$, respectively. The scaled derivative is $-22864$. The gcd in (1) is one.

The whole polynomial has additional information. Its roots are the rationals $p^2/r_p$. Since $r_p<p$ they have numerator $p^2$ in lowest terms. For $F=X$ one recovers every prime from the interpolated polynomial, even without further directions. Such interpolation and root recovery are downstream operations.

## 3. One variable suffices

Choose $h$ so that at each $p\mid N$ the roots of $F(X+ih)$ are disjoint for $0\le i<w$. A sufficient public certificate is
$$
 \gcd\big(N,\operatorname{Res}_X(F(X),F(X+jh))\big)=1
                 \qquad(1\le j<w).
$$
For existence, take $K=w(w-1)d^2+1$ and include $K$ in the preliminary trial division. At fixed $p,j$, a forbidden $h$ must be the difference of two roots in the algebraic closure divided by $j$. There are at most $d^2$ possibilities. The integers $1,\ldots,K$ are distinct modulo each remaining $p$. The union over at most $w(w-1)$ pairs cannot cover this list. Testing the resultants takes polynomial time by integer determinants with polynomial bit length. A certificate can also succeed well below this sufficient threshold.

Now take the length-$j$ counts
$$
 A_j=\#\{x\bmod N:\gcd(N,\prod_{i=0}^{j-1}F(x+ih))=1\}
     =N\prod_{p\mid N}(1-jr_p/p).
$$
The same proofs give
$$
 \boxed{\displaystyle R=\frac{N}{\gcd(N,A_1,\ldots,A_w)}
                      =\frac{N}{\gcd(N,A'(0))}.}                 \tag{2}
$$
In the last expression $A(T)=N\prod_p(1-Tr_p/p)$. For a squarefree $N$ and $F=X$ the quantity $-A'(0)=\sum_{p\mid N}N/p$ is the familiar [arithmetic derivative of Barbeau](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/remarks-on-an-arithmetic-derivative/1FD7F09AD3972692FC97BB23A21D0BD8). With multiplicities the ordinary derivative includes $e$ at $p^e$ and the avoidance slope does not. For general $F$ the weights are root counts.

The shift certificate is unnecessary for $F=X$ with $h=1$ and prime divisors larger than $w$. Here $A_j$ counts cyclic runs of $j$ units with a specified starting point, the Schemmel totient of order $j$. The roots of $A(T)$ are precisely the distinct prime factors. Interpolate at the $w+1$ integers and isolate the positive integral roots by the real-root sign variation and bisection argument of [note 65](65-small-grid-factoring.md). This gives a deterministic equivalence between computing these short run counts exactly and factoring. The number of consecutive positions tested at a start is small. The number of possible starts is still $N$.

## 4. Evidence and limits

* [Two-variable counts](avoidance-grid.csv) covered 248 directions on eight inputs. All 589 nonconstant counts agreed with independent local products. The derivative, gcd across counts and adaptive one-variable calculation agreed in every direction. Of the 100 directions with hits, 72 had a hit with fewer than five distinct roots. Replacing every positive root count by the degree would give incorrect densities there.
* [Certified shifts](avoidance-shifts.csv) gave 653 one-variable counts on 212 of 248 attempted directions. The shift had to exceed one on 35. The other 36 directions failed the search on these small inputs, for which the sufficient trial division threshold had deliberately been omitted. They were recorded as unverified by this method. The separate [two-variable controls](avoidance-loss.csv) include genuine cancellations. Neither test silently supplies the hidden prime set to the reader.
* Once $H_z$ is available, [note 196, section 1](196-interval-masses.md) gives both exact averages. A small prime removed at the start is reinserted precisely when its directly tested label vanishes. A zero character is handled directly by $H_0=N$.

The new reduction uses a fixed number of variables, polynomially many local conditions, and only public data. Exact global counts are its decisive input. No historical priority claim is made for the totient formula, interpolation or gcd argument. The tests give no evidence for a polynomial cost of summation.
