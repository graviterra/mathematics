# Two geometric products recover the unique local positions

Research derivation • 15 December 2026

There is a different route to the position information in [note 203](203-aligned-masses.md) when a geometric orbit has one matching position at each participating prime. Different primes can choose different positions. One product perturbs the target, the other perturbs the base. Their quotient after removing a known common factor measures the matching index at every such prime.

## 1. What is supplied

Take $N>1$ of bit length $b$, an upper bound $w\ge\omega(N)$, units $a,t$ modulo $N$, and a positive length $B$. Put
$$
 h=3w+1,\quad H=N^h,\quad R=H^2,\quad E=N^{2h+b},\quad
 c=a^E\bmod R,\quad y=t^{-E}\bmod R .
$$
All exponents have polynomial bit length when $w$ does. For each $p\mid N$ consider the indices $1\le j\le B$ with $yc^j=1\bmod p$. This tests the equation after removing from local orders all prime divisors of $N$. The rule differs from testing $a^j=t$ directly if a relevant order shares a factor with $N$.

Define $P(c,y)=\prod_{j=1}^B(1-yc^j)$ and request only
$$
       A=P(c,(1+H)y)\bmod R,\qquad D=P((1+H)c,y)\bmod R .
$$
These are ordinary scalar products in the same ring. They require no division. We give a polynomial-time decoder in $b,w,\log(2B)$ outside the two products.

## 2. Miss, unique match and multiple matches

At $p^e\parallel N$, a match modulo $p$ implies $yc^j=1\bmod p^{2eh}$. The order of $a^j/t$ modulo $p$ divides $E$ and is prime to $p$. The remaining exponent contains at least $p^{2eh}$, enough to kill the principal units after lifting. A nonmatch gives a unit factor in each product.

For a matching index $j$, the factors in $A,D$ are respectively $-H,-jH$ modulo $p^{2eh}$. The second identity is the first-order binomial expansion. Thus the truncated valuation of $A$ is $0,eh,2eh$ according as there are zero, one, or at least two matches. This gives a public sorting rule. For $\operatorname{sat}_N(u)=\gcd(N,u^b)$ put
$$
 S=\operatorname{sat}_N(A),\qquad
 T=\operatorname{sat}_N\left(\frac{\gcd(A,R)}{S^h}\right),\qquad M=S/T.
$$
$S$ contains every participating prime power, $T$ the repeats, and $M$ the singletons. If $M=1$ there are no singleton positions to recover.

Both representatives are divisible by $M^h$, and $A/M^h$ is a unit modulo $M^h$. Put
$$
          J=(D/M^h)(A/M^h)^{-1}\bmod M^h .
$$
At each $p^e\parallel M$ write its unique index as $j_p$. The other factors coincide modulo $p^{eh}$ and are units. Canceling the common factor proves
$$
                  J=j_p\bmod p^{eh}.                                  \tag{1}
$$
This is a discrete way to read the ratio of two derivatives at a simple zero. The coincidence of the other factors is only required at the lower precision. Each $j_p$ lies in $[1,p-1]$, since the hits repeat with a period dividing $p-1$ and there was only one in a prefix starting at one.

## 3. Why a mixed integer gives the actual small positions

The next step uses the small height of the **product of the positions**, rather than assuming the largest position occurs at every prime. Apply it to the current remaining divisor $m$ of $M$, initially $M$, retaining full prime powers. Use the lattice of coefficient vectors of integer polynomials of degree at most $w$ satisfying $P(J)=0\bmod m^h$. A basis consists of $m^h$ and $X^i-[J^i]_{m^h}$ for $1\le i\le w$.

For the proof only, the polynomial $\prod_{p\mid m}(X-j_p)$ lies in this lattice by (1). Its coefficient norm is at most its sum of absolute coefficients, at most $\prod_{p\mid m}(1+j_p)\le m$. By [Lenstra, Lenstra and Lovász basis reduction](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) we can therefore find a nonzero polynomial $P$ with
$$
               \|P\|_2\le 2^{w/2}m .
$$
This is the usual short-vector guarantee in dimension $w+1$. At every remaining $p$, $p^{eh}\mid P(j_p)$. If none of these evaluations were zero, writing $s=\omega(m)\le w$ would give
$$
 m^h\le\prod_{p\mid m}|P(j_p)|
   \le(\sqrt{w+1}\,2^{w/2}m)^s\prod_{p\mid m} p^w
   \le m^{3w}.
$$
The last inequality uses $\sqrt{w+1}\,2^{w/2}\le2^w$ and $2^s\le m$. This contradicts $h=3w+1$.

Find all integer roots in $[1,B]$ by polynomial factorization over the rationals. For each such $j$, take the saturation of $\gcd(m,1-yc^j)$ in $m$. By uniqueness this collects exactly the primes assigned to $j$. Remove the collected part and repeat on the remainder. Every round removes at least one prime, and the same precision suffices throughout. This also proves recovery when many primes chose the same index. The integer $J$ is not presumed to equal any one of the positions over the integers.

## 4. Checks and remaining cost

[The position table](lifted-positions.csv) used 28 constructed tests with 114 distinct position entries counted across rows. It included prime powers, 6 rows with a nonsingleton component, and two families with up to eight simultaneous different positions. Each nonempty singleton block in this set was recovered in one lattice round. For example with $N=415117$ the positions are 114 at 571 and 121 at 727. The two product values were computed directly from $N$ and the public parameters. The families were selected with known local orders to exercise the decoder. Independent enumeration at each known prime checked every returned block, miss and repeat.

The products still have $B$ terms. A block implementation can evaluate a length-$B$ geometric product in $\widetilde O(\sqrt B)$ times polynomial factors by evaluating a polynomial for one block at successive powers of the block ratio, with an explicit final partial block. That bound remains exponential for some $B$. [Note 205](205-period-digits.md) eliminates the need for specified unique positions and large output precision by working with a complete rational sum.
