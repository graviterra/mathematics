# Complete sums of logarithmic degree and a quadratic interpolation

Research derivation • 14 December 2026

[Note 81](81-complete-kernel.md) uses a complete sum of degree $O(b^2)$, or two of degree $O(b)$. Here the largest degree needed is $O(\log b)$. On squarefree inputs only degree two is needed. Every range is $1,\ldots,N$ for the current integer $N$. The reduction is classical and deterministic. Computing the sums from their short descriptions in polynomial time remains unresolved.

## 1. Exact valuation of a low-degree complete sum

Put
$$
                   S_d(N)=\sum_{x=1}^N\frac N{N+x^d},\qquad d\ge2 .
$$
Use the numerator of this rational number in lowest terms. Fix $p^e\parallel N$ with $p>d+1$ and $d\nmid e$. Put $m=\lceil e/d\rceil$. Then
$$
 \boxed{S_d(N)\equiv N/p^m\pmod{p^{e-m+1}},\qquad
                    \nu_p(S_d(N))=e-m.}                        \tag{1}
$$
No restriction is imposed on any other prime or its exponent.

We first record a finite sum fact. Over one complete block of length $p^a$ with $a\ge1$, the sum of any fixed integer power over the units is divisible by $p^{a-1}$ in the local ring. This includes negative powers. For $a>1$, group units by their residue modulo $p^{a-1}$. The sum over the $p$ lifts agrees with $p$ times the representative's power modulo $p^{a-1}$. Induct from $a=1$. The same bound holds for all residues for positive powers by identical grouping. If $1\le s<p-1$, the sum of $s$th powers over all residues is zero modulo $p^a$. Choose a unit $z$ with $z^s\ne1\bmod p$, possible by the polynomial root bound. Multiplication by $z$ permutes all residues, so $z^s-1$ annihilates the sum and is a unit. All assertions persist on any integral number of complete blocks.

Write $N=p^e c$. First group positions of valuation $h<m$ by $x=p^h y$ with $p\nmid y$. Expand
$$
       \frac N{N+x^d}=\sum_{j\ge1}(-1)^{j-1}
                        p^{j(e-dh)}c^j y^{-dj}.
$$
Here $e-dh\ge1$, so a finite truncation suffices at any requested precision. The units $y$ span $c$ blocks of length $p^{e-h}$. The summed $j$th term has valuation at least $j(e-dh)+e-h-1\ge e-h\ge e-m+1$.

For the other positions write $x=p^m y$ with $1\le y\le N/p^m$. Put $\delta=dm-e\ge1$. The expansion is
$$
       \frac N{N+x^d}=1+\sum_{j\ge1}(-1)^j
                              p^{j\delta}c^{-j} y^{dj}.
$$
The constant sums to $N/p^m$. When $e=m$, all corrections are multiples of $p$, as required. Otherwise the sum of the $j=1$ correction has valuation at least $\delta+e-m$ since $d<p-1$. For $j\ge2$ the general bound gives at least $j\delta+e-m-1\ge e-m+1$. This proves (1). It also explains the use of complete periods here. A pointwise reduction modulo $p$ would give only one digit.

## 2. Detecting every repeated prime without knowing its exponent

Let $L$ be least with $\operatorname{lcm}(1,\ldots,L)>b$. Then $L\le 1+\lceil\log_2(b+1)\rceil$. To see this, $L\binom{L-1}j$ divides the lcm for every $0\le j<L$. Each prime power $p^k\le L$ contributes at most one to the factorial valuation difference
$$
  \left\lfloor L/p^k\right\rfloor-\left\lfloor j/p^k\right\rfloor
                   -\left\lfloor(L-1-j)/p^k\right\rfloor .
$$
Larger powers contribute zero. The largest such binomial times $L$ is at least $2^{L-1}$ by averaging. It suffices to retain the $d$ between 2 and $L$ at which the running lcm increases.

Remove small primes through $L+1$ by trial division. One may use the original bit bound throughout or restart on each residual input. For each retained $d$ obtain
$$
                 g_d=\gcd(N,\operatorname{num} S_d(N)).
$$
If any $1<g_d<N$, recursively factor $g_d$ and $N/g_d$, allowing common primes. Otherwise the current integer is squarefree.

Indeed, if any $e\ge2$ occurs, some retained $d$ fails to divide it because $e\le b$. At that prime (1) gives $0<e-\lceil e/d\rceil<e$. Thus its contribution forces a proper gcd regardless of every other prime. Poles at different primes disappear from this particular local calculation on reducing the rational number. A single $d$ satisfying the hypothesis simultaneously at every prime is unnecessary. Conversely, on squarefree inputs (1) gives valuation zero at every remaining prime for all the retained $d$.

For example, at $N=7^6$ the choices 2 and 3 both divide the multiplicity. The first admissible choice 4 yields $\nu_7(S_4)=4$, so the gcd is $7^4$ and its complement $7^2$. Requiring coprime outputs here would discard a usable factor.

The gcd can be specified entirely by a modular sum of polynomial precision. Use $D=N^{bd+1}$, $R=ND$, $q=N+x^d$, $r=\gcd(D,q)$. Compute
$$
              T=\sum_{x=1}^N(R/r)(q/r)^{-1}\pmod R,\qquad
              g_d=\gcd(T,R)/\gcd(T,D).
$$
The bound $q<2^{bd+1}$ guarantees the inverse. This is [the cancellation calculation](80-quadratic-prefix.md) without the final saturation to full prime powers. Saturation would lose the strict intermediate valuations in (1).

## 3. The squarefree case uses only quadratic denominators

For the remaining squarefree $N>1$, take $w$ maximal with $(w+1)!\le N$, $K=2w$. Remove primes up to $2K-1$ by trial division, decreasing the parameter if desired. Skip the calculation if only 1 remains. Obtain $2K-1$ values
$$
        Q(t)=\sum_{x=1}^N\frac{tN}{tN+x^2}\pmod{N^K},
                       \quad t=1,\ldots,2K-1.                  \tag{2}
$$
All parameters are units at every prime dividing $N$. Fix such a prime $p$. Modulo $p^K$, the two expansions of a term are
$$
  \begin{cases}
    \displaystyle\sum_{j=1}^{K-1}(-1)^{j-1}(N/x^2)^j t^j,&p\nmid x,\\[4pt]
    \displaystyle\sum_{j=0}^{K-1}(-1)^j(x^2/N)^j t^{-j},&p\mid x .
  \end{cases}
$$
In either case the geometric ratio has valuation at least one because $N$ is squarefree. Hence $Q(t)$ agrees locally with a Laurent polynomial of exponents $1-K,\ldots,K-1$. Its constant term is $N/p$. This argument is only local, but the following interpolation is done directly over $\mathbb Z/N^K\mathbb Z$.

Interpolate $t^{K-1}Q(t)$ by a polynomial of degree at most $2K-2$ using the displayed samples. All node differences are units by the trial division. Its coefficient of degree $K-1$ is an integer residue $V$ with $V=N/p\bmod p^K$ for every $p\mid N$. Now apply the integer moment decoder in [note 81](81-complete-kernel.md). This recovers every factor.

Sections 2 and 3 use only polynomially many calls and polynomial additional work. Every recursive proper split increases the number of factors in the partition by one, so there are fewer than $b$ splits even though they may be noncoprime. The initial sums use degree $O(\log b)$ and the last samples use degree two. The elementary algorithm to generate the samples still traverses $N$ positions. These are sufficient observations. Equivalence of computing every individual sample to factoring is not required and has not been proved here.

## 4. A way to check large multiplicities

To verify (1) independently when the chosen $p$ is known, a direct evaluation modulo $p^e$ can use far fewer than $N$ positions. Let $H=\lceil 2e/d\rceil\le e$. All terms at multiples of $p^H$ equal 1 modulo $p^e$, contributing $N/p^H$. For each $0\le h<H$, take
$$
             x=p^h(r+pY),\quad 1\le r<p,\quad
                         0\le Y<N/p^{h+1}.
$$
After dividing numerator and denominator by $p^{\min(e,dh)}$, write the term as
$$
                    A/(A+B(r+pY)^d)
$$
with $A=N/p^{\min(e,dh)}$, $B=p^{\max(0,dh-e)}$. The denominator at $Y=0$ is a unit because $d\nmid e$. Every coefficient of degree $j>0$ is divisible by $p^j$. Inverting by geometric expansion about zero preserves this divisibility, so the value is a polynomial of degree below $e$ modulo $p^e$.

Sum over the $p-1$ choices of $r$ at each $Y$ to get $F_h(Y)$. With $\Delta F(Y)=F(Y+1)-F(Y)$ and $U=N/p^{h+1}$ use
$$
          \sum_{Y=0}^{U-1}F_h(Y)\equiv
          \sum_{j=0}^{e-1}\binom{U}{j+1}\Delta^j F_h(0)
                                                       \pmod{p^e}.
$$
This is binomial interpolation and summation over the integers, requiring no inverse of a factorial modulo $p^e$. It follows by expanding the shift as $1+\Delta$ at each nonnegative integer and using the hockey-stick identity. The cost is polynomial in $b$ and $p$. The dependence on the value of $p$, and the need to know $p$ to form the classes, are important limitations.

## 5. Experiments

The [small-degree scan](small-degrees.csv) tested 6,108 sums on all integers from 2 through 2,047, including inputs with small primes for local checks. There were 7,992 qualifying local checks of the valuation in (1), and 507 full rational comparisons. Of 1,662 proper gcds, 1,239 had a common factor with the complementary divisor. Among the 547 inputs satisfying the global small-prime restriction, 28 had a repeated prime and all 28 produced a proper split. Every qualifying squarefree input in the interpolation test was recovered, 354 inputs from 6,042 quadratic samples.

The [large multiplicity checks](degree-depth.csv) used section 4 at 20 triples of parameters and degree choices, reaching exponent 180 and 738-bit inputs. They checked (1) including the first nonzero digit, using 469,024 term evaluations over 252 levels. Nine also compared the entire residue modulo $p^e$ to a direct loop. The larger examples included $e=60,120,180$, all divisible by every degree from 2 through 6. Degree 7 works in these examples.
