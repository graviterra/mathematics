# Which short-period floor parities suffice for factorization?

Research derivation • 14 December 2026

Let $b$ be the bit length of odd $N>1$. Every slope below is $a/D$ with $a,D$ **polynomial in $b$**. The bit applied to $x$ thus has period at most $2D$, even when $N$ is exponentially larger. The questions are nonadaptive on each fixed input and fixed weight. The inversion in [note 64](64-small-grid-inversion.md) permits the following three conclusions.

| Filter for $0<x<N$, with $g=\gcd(x,N)$ | Result with the parity answers supplied |
|---|---|
| $g>1$ | Deterministic factorization on $\omega(N)\le K\log_2 b$ for any fixed $K$, including semiprimes |
| Jacobi symbol $(r/g)=-1$ | All prime powers belonging to primes with $(r/p)=-1$ in deterministic polynomial time. All factors in expected polynomial time by varying $r$ |
| $\Omega(g)$ odd, counting multiplicity | Every prime power in deterministic polynomial time. Evaluating this last filter even on a single general $g$ is an additional issue |

The answers are the parity of the sum of $\lfloor ax/D\rfloor$ over the indicated filter. No numerator depends on a previous answer. A supplied factorization gives every answer in polynomial time in the respective domains. This last point is crucial because a short period by itself need not make summing over a gcd condition easy.

## 1. A sparse hidden list

Let $\mathcal T$ be an unknown set of at most $t$ distinct positive divisors of $N$ and suppose the weight at $x$ is
$$
                      B(x)=\sum_{d\in\mathcal T}[d\mid x]\pmod2.
$$
Assume we know $|\mathcal T|\bmod2$. This is exactly the total coefficient needed to undo the invisible term in note 64. If the total is unknown, the same argument recovers the set with $N$ inserted or removed to give even cardinality. Allow one more element in the bound in that case. A proper divisor is unaffected.

For each selected odd prime $\ell\nmid N$, the inversion gives the set of nonzero classes up to sign with **odd multiplicity**. Its cardinality is at most $|\mathcal T|$ and equality holds exactly in the absence of collisions. At equality we know the monic polynomial
$$
             H(Y)=\prod_{d\in\mathcal T}(Y-d^2)
                           \pmod\ell .                             \tag{1}
$$
Collisions are possible only at prime divisors of
$$
             E=\prod_{\{d,e\}\subseteq\mathcal T,\ d\ne e}|d^2-e^2|.
$$
This nonzero integer has $\log_2 E\le b t(t-1)$. No coefficient of (1) has absolute value exceeding $\prod_d(1+d^2)\le 2^{(2b+1)t}$. Select distinct odd primes coprime to $N$ until their product exceeds
$$
                  2^{bt(t-1)+(2b+1)t+1}.
$$
This bound uses only the parameters. Discard every prime whose observed cardinality is below the maximum. At least one collision-free prime survives and the retained product exceeds twice the coefficient bound. Recover $H$ by signed Chinese remaindering. No correspondence between different residue lists is needed.

For an elementary bound on the primes used, every $\binom{2m}{m}$ divides $\operatorname{lcm}(1,\ldots,2m)$, by the per-level factorial floor difference of 0 or 1. The binomial is at least $2^{2m}/(2m+1)$ by summing its row. Prime powers above the first contribute at most $\sqrt{2m}\log_2(2m)$ to the base-two log of the lcm, since each base is at most $\sqrt{2m}$. Discarding 2 and prime divisors of $N$ costs at most $b+1$ more bits. Therefore a search up to $O(1+bt^2)$ suffices. Trial division of these **auxiliary integers** uses polynomial work. The central binomial bound here proves a size estimate only. No large binomial is formed by the algorithm.

Extract the positive integer roots by bisection on $[0,N^2]$. The number strictly above an integer $z$ is the number of sign changes in $H(Y+z)$ ignoring zeros. Indeed Descartes' rule gives upper bounds on positive and negative roots. The two variations sum to at most the degree after discarding roots at zero, and all roots are real, forcing equality in both. The same signed-coefficient argument is used in [note 27](27-residue-counts.md). Exact square roots then give $\mathcal T$. The number of occupied subintervals at any depth is at most $t$, the depth is $O(b)$ and the translated coefficients have polynomial bit length.

## 2. Three filters

**Ordinary nonunits.** The nonempty subsets of the distinct primes dividing $g$ are odd in number exactly when $g>1$. Thus $\mathcal T$ consists of all squarefree divisors of $N$ greater than one, of size $2^{\omega(N)}-1$ and odd total. Under the stated promise use the public upper bound $\lceil b^K\rceil$ with $K$ rounded up to an integer if needed. Filter the recovered list by primality testing or retain its minimal elements under divisibility. Those are the distinct prime divisors. Repeated division gives the exponents.

On a distinct semiprime $pq$ the list is $\{p,q,N\}$, and $N$ makes no contribution to the slope answers. In that case one can simply use the two-element list $\{p,q\}$ and total zero. The [two-coefficient query](02-linear-reduction.md), these short-period unweighted parities and factoring are therefore equivalent by deterministic polynomial-time reductions on distinct odd semiprimes. The observations can all be specified before receiving answers. This removes the long denominator and adaptive reciprocal search in [note 63](63-grid-reciprocity.md) for this application.

**Jacobi weights.** For a unit $r\bmod N$ put $\lambda_p(r)=[(r/p)=-1]$. The Jacobi definition gives
$$
 [(r/g)=-1]=\sum_{p^e\parallel N}\lambda_p(r)\sum_{h=1}^e[p^h\mid x].
$$
Thus $\mathcal T$ consists precisely of the powers of primes with negative sign, through the exponent in $N$. Use $t=b$, and use $[(r/N)=-1]$ as the total. For a fixed $r$ the recovered list includes each selected prime itself. For a uniform random unit each fixed prime is selected with probability $1/2$ by CRT. Repeating independently until division by the recovered primes leaves one has expected $O(1+\log b)$ rounds by the union bound $b\,2^{-j}$ after $j$ rounds. Uniform units can be obtained by rejection. Indeed if there are $v$ distinct primes in increasing order, the $j$-th is at least $j+1$, giving acceptance probability at least $\prod_{j=1}^v j/(j+1)=1/(v+1)$. The procedure has verifiable answers and uses no conjecture on the smallest quadratic nonresidue.

**Parity of the number of prime factors.** Take every prime power $p^h\mid N$, $h\ge1$, once. This gives exactly $\Omega(g)\bmod2$. Use the zero-total convention and $t=b+1$. If $N$ itself is toggled, all proper prime divisors of a composite still appear. One can test for prime inputs separately using [Agrawal, Kayal and Saxena](https://doi.org/10.4007/annals.2004.160.781). This variant drops the random choice and replaces the Jacobi weight by a different arithmetic function. No assertion of an efficient pointwise algorithm for that weight is made.

**Converse.** Each term $d$ in any of the three lists contributes
$$
          \sum_{j=0}^{N/d-1}\lfloor ad j/D\rfloor .
$$
Use the Euclidean recursion in [note 59](59-gauss-lift.md). Known factors give every required list in polynomial time on the domains indicated, including all exponents for the last two. For unrestricted nonunits, the squarefree list can have superpolynomial size. The bound here does not cover that case.

## 3. A shorter arithmetic target

On all odd inputs, it would suffice to compute, in polynomial bit time, the Jacobi-weighted parity for odd $a<2D$ and
$$
 D=16\ell\cdot 2^{\nu_2(\ell-1)}\cdot 2^{\lceil\log_2\ell\rceil},\qquad
                         \ell=O(b^3)\text{ prime},\ \ell\nmid N .
$$
The result would be expected polynomial time for complete factoring and hence for every [coefficient decision](01-signatures.md). A deterministic version follows from the third filter, if one can evaluate its aggregate. For even $N$, remove its powers of two first and use the original coefficient indices. The coefficient at any positive index has 2-adic valuation one.

The numerator, denominator and the whole period of the individual floor bit have become small integers. The unweighted and Jacobi filters are also cheap on one position. What is still missing is a polynomial evaluation of their sum over the full range. Replacing the range by one period of the floor bit would also replace the gcd distribution, which need not be periodic at that length.

This argument is a reduction and a classification of the needed data. It supplies no solution of classical polynomial-time factoring, no lower bound on that problem and no proof of historical priority.
