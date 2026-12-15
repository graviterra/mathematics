# All but one possible large gcd in an interval

Research note • 14 December 2026

The central point is that every candidate offset supplies **two** congruences for the same divisor. The powers of two in those congruences have a short relation determined by $i,b$ alone. One relation works simultaneously for the whole interval.

Here $N$ is any odd integer greater than one. Use $A=2^i$, $B=2^b$ and one of the two [intervals in note 08](08-two-intervals-and-small-roots.md). Set $X=|\delta|$. We only need offsets $x$ with the prescribed sign and parity, $0<|x|<X$. Put $z=\delta-x$ for the difference interval or $z=x-\delta$ for the reflected interval. In either case $|x|+|z|=X$. A deficient prime must divide at least one

$$
                 g_x=\gcd(N,A+x).
$$

This is exactly the odd part of $\gcd(A+x,B-z)$. Subtract the two arguments in the difference case to get $N$. Add them in the reflected case to get $2N$.

## 1. Eliminate both large numbers

For any integers $s\ge1,t\ge0$, set $r=si-tb$ and define

$$
 F_{s,t}(x)=2^{\max(-r,0)}(-x)^s-2^{\max(r,0)}z^t .
$$

Then

$$
 \boxed{g_x\mid F_{s,t}(x).}
$$

Indeed $2^i\equiv-x$ and $2^b\equiv z$ modulo $g_x$. Raising to the two indicated powers and aligning the powers of two proves the claim.

If $F_{s,t}(x)\ne0$, then $g_x\le 2^{1+|r|}X^{\max(s,t)}$. **At most one offset can escape this bound.** To have equality to zero the magnitudes must agree. As $y=|x|$ runs from 0 to $X$, one magnitude is strictly increasing as $y^s$ and the other is nonincreasing as $(X-y)^t$. The sign of $x$ is fixed. The possible exceptional integer is found by binary search followed by the signed test.

For $X<A$, $X\ge2$, choose an integer $H\ge1$. Two of the $H+1$ fractional parts $ki/b$ for $0\le k\le H$ belong to the same one of $H$ equal half-open intervals. Their difference gives $1\le s\le H$, $0\le t\le H$, $|si-tb|\le b/H$. Thus all but at most one $g_x$ satisfy

$$
       \log_2 g_x\le1+b/H+H\log_2 X.
$$

Take $H=\lceil\sqrt{b/\log_2 X}\rceil$. For $X$ polynomial in $b$ the bound is $O(\sqrt{b\log b})$ **bits**. Trial division to this bound is subexponential and may still cost more than any polynomial. When $A\le X$, the simpler bound $g_x\le A+X$ already works. Empty intervals need no search.

An important consequence for polynomial widths is a reduction to **one** possible large component and small residuals. Trial divide $N$ up to the size bound, evaluate every prime found, and handle any uncovered primes dividing the exceptional gcd. It would be incorrect to stop after finding the exceptional integer. Its gcd can still be composite.

## 2. Polynomial-time families with no prime-size promise

Fix $s,t$ and take $|si-tb|=O(\log b)$ and $X\le b^K$ for fixed $K$. Then the size bound itself is polynomial. If there is no zero of $F$ at an eligible offset, trial division through the bound followed by full local valuations decides the problem in polynomial time, including repeated factors. If the exception is present, the same conclusion holds whenever its gcd can be factored in polynomial time, for example when it is a prime power. This is a testable sufficient condition.

There are infinite families with no exception, even when $A$ and $B/A$ are both exponential. Take $i=md$, $b=nd$ with fixed coprime $1\le m<n$, and let $s=n,t=m$.

* For the **difference** interval, $x$ and $z$ have opposite parity since $\delta$ is odd. Thus $(-x)^n-z^m$ is odd and never zero. Every fixed rational exponent ratio works.
* For the **reflected** interval with $i\ge2$, $X\equiv2\pmod4$. If $\delta>0$, $x>0$ and $z<0$. Equality requires both $m,n$ odd because the two bases are negative and $m,n$ are coprime. If $\delta<0$ both $|x|,|z|$ are even and their sum is $2\bmod4$. One has 2-adic valuation 1 and the other has strictly larger valuation. Equality would give $\nu_2(|x|)=km$, $\nu_2(|z|)=kn$ for a positive integer $k$, forcing $m=1$. Thus both signs are free of exceptions when $m>1$ and $mn$ is even.

For example, take $i=2d,b=3d$. In **both** intervals every deficient prime is at most $X^3+X^2$ for $X\ge1$. The full decision needs only small prime tests when $X$ is polynomial in $b$. The old linear bound could grow like $2^d X$. This conclusion requires no supplied factorization or roughness assumption.

For $s=2,t=1$ the residual is quadratic. With $2i\ge b$ it is $x^2-2^{2i-b}z$. Its size is at most $X^2+2^{2i-b}X$. This explains the low-degree structure of the first [lattice certificates](lattice-certificates.csv). The separate [controls](lattice-controls.csv) exceed this simple size test.

## 3. The exact exceptional factor

Assume $0<X<A$. For an eligible offset write

$$
 u=\nu_2(|x|),\quad v=\nu_2(|z|),\qquad
 U=-x/2^u,\quad V=z/2^v,\qquad
 e=\gcd(i-u,b-v),\quad m=(i-u)/e,\quad n=(b-v)/e .
$$

The positive integers $m,n$ are coprime. The letters $m,n$ here are local to this construction. If $F_{s,t}(x)=0$, comparison of powers of two gives $s(i-u)=t(b-v)$. Thus $(s,t)$ is a positive multiple of $(n,m)$. In particular $|U|^n=|V|^m$.

If $U^n\ne V^m$ but the magnitudes agree, $g_x=1$. In fact $g_x$ divides $U^n-V^m$ and is coprime to $2UV$.

If $U^n=V^m$, there is a unique signed odd integer $w$ with $U=w^m,V=w^n$. This follows by examining prime exponents and then the signs, since at least one of $m,n$ is odd. One can compute $w$ by exact integer roots. Then

$$
              \boxed{g_x=2^e-w.}
$$

To see this, put $Z=2^e$. The two gcd arguments are $2^u(Z^m-w^m)$ and $2^v(Z^n-w^n)$. Modulo their odd gcd, $Zw^{-1}$ has both its $m$th and $n$th powers equal to 1. Bézout gives $Z\equiv w$. The converse divisibility follows by factoring differences of powers. Here $|w|<Z$ follows from $|x|<A$.

This classifies the exceptional gcd exactly, without assuming it prime. The offset can be located and the gcd written down cheaply even if $X$ is large. The work of deciding what happens inside that integer remains.

## 4. Why the exception can either help or hurt

Keep the exact case above. Let $G=Z-w$, $P=m|x|+n|z|$, and $p$ be an odd prime dividing $G$ with $p>P$. Write $G=p^a K$, $p\nmid K$. Then

1. $\nu_p(N)=a$.
2. For each $1\le h\le a$, both quotient parities are zero.
3. If also $p>PK$, then at **every** level $a<h\le2a$, the sum of the two parities equals 1 in the difference case and 0 in the reflected case.

Consequently such a prime is always compensated in the difference case. In the reflected case it certifies a negative answer if $B<p^{2a+1}$. The last inequality precludes any higher contribution.

**Proof.** Regard $A=2^u Z^m$ and $B=2^v Z^n$ as functions of $Z=w+G$. The constant terms are $-x,z$ and the linear coefficients are $\alpha=-mx/w$, $\gamma=nz/w$. In the difference case $N=B-A-\delta$ has zero constant term and linear coefficient $(nz+mx)/w$. In the reflected case $2N=B+A+\delta$ has zero constant term and linear coefficient $(nz-mx)/w$. In each case the linear coefficient has magnitude $P/|w|$ and is nonzero by the signs of $x,z$. It is a unit at $p$, proving the first assertion.

For $h\le a$ use the multiples $A+x$ and $B-z$. If $\delta>0$ then $x$ is odd and $A$ lies just below the odd multiple $A+x$. If $\delta<0$ then $x$ is even and $A$ lies just above an even multiple. As $p>X$ these determine even quotients. For $B$ one obtains the same parity by the endpoint complement, since $E=A+\delta$ lies just across that multiple. This proves the second assertion.

For the third, all terms of degree at least two in $G$ are divisible by $p^{2a}$. Their sums are even for each of $A,B$. To check the latter fact, $G$ is odd, and the constant and linear coefficients have the same parity in each polynomial. Indeed for odd $x$ we have $w^m=-x<0$, so $m$ is odd. For odd $z$ we have $w^n=z<0$, so $n$ is odd. Even constants already give even linear coefficients. Subtracting those terms from the even values $A,B$ leaves even sums.

The remaining expressions $\alpha G-x$ and $\gamma G+z$ have the signs of $\alpha,\gamma$, respectively. Their magnitudes are strictly below $p^{a+1}$ since $|\alpha|K,|\gamma|K\le PK<p$ and $|x|,|z|<p^a$. Dividing by $p^h$ for $a<h\le2a$ therefore gives a floor of $-1$ for each negative sign and 0 for each positive sign. The removed high terms contribute even integers. In the difference case the signs are opposite. In the reflected case both are positive. This proves the claim.

### Concrete checks and limits

The difference family $A=2^i$, $B=2A^2$, $N=B-A-3$ has $x=1$, $z=2$, $G=A+1$, $P=5$.

* At $i=16$ the prime 65537 gets no first contribution and one second contribution. It is compensated.
* At $i=15$ the prime 11 divides $G$ and all eight possible levels miss. At $i=34$ the prime 26317 divides $G$ and all four possible levels miss. These illustrate why the cofactor condition cannot simply be dropped.
* At $i=182$ the prime 1093 has exponent two in $G$ and in $N$. The parity pairs at levels 1 through 5 are $(0,0),(0,0),(0,1),(0,0),(1,1)$. This is an example of higher compensation outside the sufficient condition.

In the reflected case $N=93$, $A=64$, $B=128$, $\delta=-6$, $x=-2$, $z=4$, $G=31$. The prime 31 contributes nothing, so the answer is no.

## 5. Audit

For odd $3\le N\le65535$, all $i<b$, and each endpoint with $X\le129$, direct coefficients gave the following counts. The difference cases overlap the original interval census.

| Quantity | Difference | Reflected |
|---|---:|---:|
| Cases | 9,584 | 5,217 |
| Eligible offsets | 285,176 | 155,013 |
| Cases with answer yes | 8,375 | 4,515 |
| Cases with answer no | 1,209 | 702 |
| Offsets with $X<A$ and exact signed relation | 264 | 914 |
| Equal magnitudes with wrong sign | 882 | 83 |
| Prime occurrences satisfying $p>P$ in the exact case | 14 | 154 |
| Also satisfying $p>PK$ | 9 | 92 |
| Reflected cases certified locally by $B<p^{2a+1}$ among those occurrences | — | 87 |

The checks found zero discrepancies. The simulation factored residuals and exceptional gcds for validation. Its successful decisions are not a polynomial cost estimate for unrestricted inputs. See [the replay guide](REPLAY.md).
