# Why jumping to large modular powers usually misses the required mass

Research derivation • 15 December 2026

[Note 196](196-interval-masses.md) detects a hit of a character by finding a root of a public period polynomial modulo an unknown prime factor. Its expensive part is reaching a root. One possible shortcut is to jump to shifted powers with huge exponents, even inside other number fields, and take a gcd of a norm. Here is a counting result about this attempt on balanced prime pairs. It extends the order argument of [note 188](188-polynomial-periods.md) to arbitrary polynomial targets, products of powers with different bases and a restricted class of floors. The result does not use a Riemann hypothesis.

## 1. Class of evaluations

Fix constants $0<\eta<\alpha<1/2$ and $K>0$. For the box $p,q\in[X,2X)$ of distinct primes put $N=pq$, $b=\lceil\log_2(4X^2)\rceil$. Allow a predetermined dictionary of at most $\exp(b^\eta)$ tests. Polynomially many choices depending on the bit length are covered by enlarging $\eta$ slightly. For each test allow the following data.

* A monic squarefree integer polynomial $D$ of degree $1\le d\le b^K$. Work in $\mathcal A=\mathbb Z[T]/D$. Degree one includes ordinary arithmetic. Choose elements $a_0,\ldots,a_J$ represented by integer polynomials of degree below $d$, all with nonzero norms.
* For each $1\le j\le J\le b^K$ choose nonzero integers $c_j$, integers $t_j$, and positive $s_j$ with $\prod_j s_j\le\exp(b^\eta)$. Sparse exponents are covered by taking some $a_j=1$. At least one positive-index base $a_i$ has **no** root of unity among its complex images. Equivalently $\operatorname{Norm}(a_i^m-1)\ne0$ for every $m>0$.
* A nonzero integer target polynomial $F$ of degree at most $b^K$. Coefficient bit lengths for the test data are at most $b^K$.

Define
$$
 Z_N=a_0\prod_{j=1}^J a_j^{\lfloor(c_j N^j+t_j)/s_j\rfloor}
           \pmod N,\qquad
               g_N=\gcd(N,\operatorname{Norm}(F(Z_N))).
$$
Discard cases with a noninvertible base as exceptional even if the algorithm can already split on it. The output includes the possibility of using a translated target such as $F_z(T+h)$, and a single base raised to a polynomial in $N$ by repeating the base. The test costs are measured using binary exponentiation. Integer polynomial expressions in $N$ in a base or target reduce to their constant terms in the coefficient ring modulo $N$. The hypotheses must hold after this reduction.

**Claim.** Outside a fraction $\exp(-\Omega(b^\alpha))$ of the ordered prime pairs, every dictionary test simultaneously gives $g_N=1$. One may choose tests adaptively from the dictionary. The claim holds even if an algorithm can inspect the entire dictionary and select any factor of the product of test norms. It is a statement about which primes can occur in the norms. It places no restriction on subsequent computations using their full residue values for some different purpose.

## 2. Forcing a large prime in an order

First fix one test and one designated nontorsion base $a_i$. Remove primes dividing any base norm, the discriminant of $D$ or the content of $F$. These exclusions cost polynomially many primes, by determinant bounds. All remaining components at $p$ are finite fields of sizes $p^f$ with $f\le d$.

For $m\le X^{1/3}$ an image of $a_i$ of order $m$ implies $p\mid\operatorname{Norm}(a_i^m-1)$. By the hypothesis this integer is nonzero. Its log magnitude is $O((m+1)\operatorname{poly}(b))$, using the ordinary polynomial root bound on each complex image. The union of such primes has size $O(X^{2/3}\operatorname{poly}(b))$. Therefore at every remaining $p$ each image has order above $X^{1/3}$.

Put $Y=\exp(b^\alpha)$. We need a large prime divisor of the order even when the residual degree grows. Uniformly over $1\le f\le b^K$, outside a fraction $\exp(-\Omega(b^{1-\alpha}))$ of the integers $p\in[X,2X)$ the part of $p^f-1$ supported on primes through $Y$ has size less than $X^{1/3}$. Here are details to make clear the quantitative range.

If the smooth part reaches that size it has a divisor $m\in[X^{1/4},X^{1/4}Y]$ supported through $Y$. Write $g_f(m)$ for the number of $f$th roots of unity modulo $m$. Counting possible residues and taking $\sigma=1/\log Y$ bounds the exceptional fraction by
$$
 2X^{-\sigma/4}
 \prod_{r\le Y,\ r\ \mathrm{prime}}
    \left(1+\sum_{k\ge1}g_f(r^k)r^{-k(1-\sigma)}\right).
$$
For $r\mid f$ use $g_f(r^k)\le 2f$ by the unit group of a prime power. Their total contribution to the log of the product is $O((\log b)^2)$. For $r\nmid f$ one has $g_f(r^k)=\gcd(f,r-1)$ by lifting simple roots. As $r^\sigma\le e$, their log contribution is at most a constant times
$$
 \sum_{r\le Y}\frac{\gcd(f,r-1)}{r}
 \le \sum_{u\mid f}\varphi(u)\sum_{1\le j\le Y/u}\frac1{1+uj}
 \ll \tau(f)(1+\log Y)=b^{\alpha+o(1)} .
$$
Here the left sum is over primes. The elementary divisor bound $\tau(f)=b^{o(1)}$ in this range follows by bounding $k+1\le r^{\epsilon k}$ for sufficiently large primes and absorbing a fixed constant for each of the finitely many smaller primes. The negative term of order $b^{1-\alpha}$ dominates, including the sum over all degrees. Passing to primes costs only a polynomial in $b$.

It follows that in each component some prime $r>Y$ divides the order of $a_i$. We may ensure $r$ divides none of the nonzero $c_j$ or $s_j$. Indeed there are only polynomially many prime divisors of their product. For each such prime above $Y$, the event $r\mid p^f-1$ costs at most $f(X/r+1)$ choices of $p$ for each $f$. Remove these exceptions. These estimates permit different large primes in different components.

## 3. Counting the other prime

Fix a remaining $p$, a component field and one of its primes $r$ from section 2. A nonunit norm at $p$ requires a root of $F$ in some such field. There are at most $\deg F$ choices in the selected component. For a chosen root $x$ consider the cyclic subgroup generated by the positive-index bases $a_1,\ldots,a_J$ in that field. If $x/a_0$ is outside the subgroup there is no solution. Otherwise take a surjection of this subgroup onto $\mathbb F_r$ in additive notation, writing $v_j$ for the images of $a_j$ and $v$ for the image of $x/a_0$. At least one $v_j$ is nonzero since the subgroup order is divisible by $r$ and the indicated elements generate it. This is a counting device. No logarithm in a large field needs to be computed.

For fixed residues $0\le h_j<s_j$ of the numerators defining the floors, the equality $Z_N=x$ forces
$$
               \sum_{j=1}^J \frac{v_j}{s_j}
                   (c_j p^j q^j+t_j-h_j)=v\pmod r.
$$
This is a nonconstant polynomial in $q$ of degree at most $J$. Indeed $r\nmid p$ since $r\mid p^f-1$, the denominators and coefficients are units, and the nonzero terms in positive degree have different degrees. Consequently at most $J(X/r+1)$ choices of $q$ occur for each residue pattern. Allow every such pattern, even inconsistent ones. For this test all component fields together cost at most
$$
          d\,\deg(F)\,J\left(\prod_j s_j\right)(X/Y+1)
$$
choices per eligible $p$. The same argument with $p,q$ reversed controls the other side of the gcd. Combining the exceptions, normalizing by the count of prime pairs, and taking the dictionary union proves the claim because $\eta<\alpha<1/2$.

A particularly useful distinction is that this argument only requires **one** designated nontorsion base. The residues of the other bases may be correlated with it. The distinct positive powers of the cofactor keep them from canceling the whole polynomial. The argument could fail for several bases with the same power and a large multiplicative relation. It gives no general bound for sums of powered elements, iterated reductions with unbounded remainders, a changing number field chosen outside the dictionary, or bases consisting entirely of roots of unity.

## 4. A quantitative consequence for ordinary shifts

If one only tests small integer arguments $h$, every candidate prime must divide a nonzero integer $F_z(h)$, since the period polynomials of note 196 have degree greater than one and are irreducible over the rationals. A polynomial list of polynomial-bit arguments fixed per box can reach only polynomially many primes by the height bound. The same holds for rational arguments with such numerators and denominators after clearing denominators. This explains the severe limitation of merely extending the short windows by polynomial factors. It also applies to arbitrary powers of $N$ used as additive shifts within integer polynomials, by reduction at $p$. Section 3 is needed for powers with $N$ in the exponent since those do retain information about the other prime.

For fixed order 5, the coordinates 11, 31 and 41 of [note 196](196-interval-masses.md) have a concrete nonzero target on every pair of primes exceeding 41. Every hidden row has at least six projective queries through it, since its kernel has dimension at least two. A method that records a contribution only on a nonunit norm therefore misses actual positive masses on almost every balanced pair under the dictionary assumptions. This is separate from the issue of whether one such small fixed frame would suffice to reconstruct the primes.

## 5. Public experiments

The [power probes](mass-power-tests.csv) use the five ordinary U products of [note 183](183-width-tests.md), of widths 258 through 1024 bits. Each test block takes one argument and multiplies all 31 period polynomial values before the norm and gcd. This exactly tests whether any individual norm is a nonunit. For $a=2,\ldots,9$, take both the scalar $v=a$ and $v=a+T$ modulo $\Phi_7(T)$. The latter has no torsion conjugate because $|a+\zeta_7^i|>1$ for all primitive seventh roots. Use
$$
 v^N,\quad v^{N-1},\quad v^{N+1},\quad v^{(N-1)/2},\quad
 v^{N^2-1},\quad v^{N^3+N+1},\quad
 v^{2^b(N-1)},\quad v^N(v+1)^{N^2}(v+2)^{N^3}.
$$
Here $b$ is the actual bit length, a bounded set of choices in the proof's box. Add each of $-1,0,1$ to the result. The reader used only the public products. For the extension version use the norm in the rank-six algebra. All 1,920 block gcds were 1, covering 59,520 individual evaluations. A separate check with reference primes counted 12 prime incidences at each input including ten projective queries with exactly one contributing prime. The arithmetic targets were present.

The present proof excludes these particular ways of shortening the average by looking for roots. It gives no impossibility theorem for measuring the average from $N$. In particular it leaves open calculations using the whole collection of units without asking any individual norm to vanish.
