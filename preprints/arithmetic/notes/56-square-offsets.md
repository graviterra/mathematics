# Computing the gcd from square offsets and small primes

Research derivation • 14 December 2026

The identities of [note 53](53-square-identities.md) give a direct algorithm with both yes and no answers. Its promise is checkable on the input. The uncovered part can still contain an arbitrary hard composite.

## 1. The offset theorem

Take a row of the table in note 53, a positive even $L$, $Z=L^2$ and positive odd $w$ with $\gcd(w,dL)=1$. Suppose $M=dZ+\sigma w^2>1$. Use the same $A=aZ$, $B=RZ$ as before. Then **every divisor $D>Kw^2$ of $M$ has an odd floor at $A$ or $B$**, with the row's constant $K$.

Indeed, for $y=M/D$, the square of $dL/w$ modulo $y$ equals $-\sigma d$. Inverses exist by the coprimality assumption. The allowed residue list is unchanged. For each positive $r\in\{a,R\}$ with odd ideal floor, put $u=[ry]_{2d}$, allowing half-integers, and define

$$
 g_r(y)=\begin{cases}
 2d-u & \sigma=-1,\\
 u-d & \sigma=+1 .
 \end{cases}
$$

Both gaps are strictly positive whenever used, since $d$ cannot divide the numerator after clearing the power-of-two denominator. The change in the scaled quantity $ry$ is $-\sigma r w^2/D$. So one odd floor survives for

$$
 D>w^2\max_{y\ \mathrm{allowed}}
       \min_{\substack{r>0\\\lfloor ry/d\rfloor\ \mathrm{odd}}}
                   \frac r{g_r(y)}=K w^2.
$$

The table gives the indicated finite maxima. As an example for $d=13,a=1$, the six classes $1,3,9,17,23,25$ each have at least one suitable bit. At 9 the large multiplier gives $144\bmod26=14$ and gap 12. At 3 it gives $48\bmod26=22$ and gap 4, attaining $K=4$. This bound suffices regardless of whether it is optimal over actual inputs. For $w=1$ note 53 removes the cutoff entirely.

## 2. Direct decision

For $N=M$ check only primes $p\le\lfloor Kw^2\rfloor$ dividing $N$. For each, compute the entire sum

$$
 v(p)=\sum_{h\ge1}
   \left((\lfloor A/p^h\rfloor\bmod 2)+(\lfloor B/p^h\rfloor\bmod 2)\right)
$$

and compare to $e=\nu_p(N)$. Terms vanish once $p^h>B$. All other primes have at least $e$ contributions by section 1. Thus divisibility holds exactly when each checked prime passes. In fact

$$
 \gcd(N,F(A)F(B))=
 N\Big/\prod_{\substack{p\mid N\\p\le Kw^2}}p^{\max(0,e-v(p))}.
$$

Use $L=2^m$ and the actual indices for the original problem. In the first row with $a=0$ any extra index may be used, including 1. Include its actual floor terms when checking small primes. For $w\le b^c$ with fixed $c$ all computations cost polynomial time in $b$. Given only the input, try matching the larger index to $RZ$, verify the smaller one as needed and test whether $\sigma(N-dZ)$ is an odd square in range by integer square root. A positive row need not be unique. The powers of two in $A,B$ have at most $b+1$ bits.

For example $L=4,d=13,w=5,\sigma=-1$ gives $N=183=3\cdot61$, $A=16,B=256$ and $K w^2=100$. The two quotients at 61 are 0 and 4, with no higher contributions, yielding a no answer. This demonstrates why the offset cannot simply be ignored.

## 3. Combining several certificates for an arbitrary input

The candidate $M$ need not equal $N$. Choose a polynomial list of rows with arguments matching the actual coefficients and offsets of polynomial size. Include single-coefficient candidates from the first row separately for each index. That row works when $2^k=4L^2$ with $L$ even. Also include the exact families from [note 54](54-square-classification.md) where they match. For its elementary families the applicable $d$ is obtained from $R$ directly.

Choose $T$ at least 2 and at least all necessary cutoffs, using zero for exact identities. For each candidate take $\gcd(M,N)$. Let $G_i,G_j$ be the lcms for each single coefficient, and $G_{ij}$ the lcm for the pair. An empty lcm is one. Form

$$
                 G=\gcd(N,\operatorname{lcm}(G_iG_j,G_{ij})).
$$

Outside primes at most $T$, $G$ divides the actual coefficient product locally. The product $G_iG_j$ is valid even when $i=j$ because there are two copies. Different claims about the same coefficient or the same pair only justify taking maxima of the exponents, hence the lcms.

Strip all primes through $T$ from $N/G$. If a factor greater than one remains, this version reports **unresolved** unless a factorization of that residual can be obtained within the chosen time bound. For each small prime and any additional prime found in a complete residual factorization, test the full exponent in $N$, including the portion that may divide $G$. All other primes have their full required exponent covered. Dividing $N$ by the product of the deficits gives the exact gcd. One can return no immediately on any verified deficit, even with other primes unresolved. The lcms after intersecting with $N$ each divide $N$ and their intermediate product is at most $N^2$.

A further flexibility follows from congruences. A candidate argument $U$ can certify an actual argument $2^k$ on the smaller divisor $\gcd(M,N,2^k-U)$. Both arguments are even and the divisor is odd. Consequently the difference is zero modulo twice each of its prime powers. This preserves every required floor parity. For two arguments intersect with both differences before combining. The cofactor calculation in section 1 must still use the original $M/D$.

## 4. Validation and what remains

[The offset tests](square-offsets.csv) give 6,676 legal index pairs, 5,754 yes and 922 no. All agreed with separate full trial factorization and factorial valuations. Of 17,455 required levels, 5,039 were above the bound, with no misses. There were 2,823 misses at or below the bound. In 1,366 yes cases a miss was compensated by another contribution. Testing just the individual required levels for a negative decision would fail.

[The large tests](square-large.csv) check the lcm and product distinction on 24 deliberately constructed inputs of 87 through 65,592 bits. With $Z=4^m$, strip 2, 3 and 5 from $13Z-1,3Z/4+1,12Z+1$ to form $X,Y,W$. For indices $2m,2m+4$ take $V=\operatorname{lcm}(X,YW)$. For equal indices $2m+4$ take $V=W^2$. Each $V$ is certified by the exact identities. Use $N=3^e V$ with $e$ equal to the total coefficient valuation at 3 or one larger. Recover the gcd from the input using the three public forms and the 3-adic count. All 12 pairs returned the predicted gcd, with equal gcds in each pair. These tests exercise the arithmetic of the construction. Their large-factor divisibility rests on the proofs in note 53. They supply no independent large-coefficient oracle.

For fixed indices, any public list of polynomially many such candidate integers, each with polynomially many bits and chosen independently of $N$ of a given length, has only polynomially many distinct prime divisors in total. This follows by bounding the logarithm of their product. Even allowing all indices up to $b$ and all polynomial-size offsets leaves the list polynomial. Consequently the list cannot cover all primes of a given large bit size, by the [prime number theorem](https://dlmf.nist.gov/27.12). The unresolved cases include products of two large primes avoiding the list. A universal extension must do more than enlarge this fixed list polynomially. The observation places no comparable restriction on input-dependent proofs.
