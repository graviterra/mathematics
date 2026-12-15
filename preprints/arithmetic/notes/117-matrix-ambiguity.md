# Changing the center while keeping every small matrix evaluation

Research derivation with the TetraStereo reviewer, Astra Ultra • 14 December 2026

A [review of the original research notes](118-correlation-review.md) led to this question. Can a polynomial number of short wrapped sums certify a central binomial coefficient when the ordinary modular binomial recurrence is also imposed? The starting example came from the reviewer's reading of the TetraStereo manuscript, section joint-invisible. We obtain a stronger obstruction with **every matrix of a growing range of sizes**, higher derivatives, and arbitrary additional small polynomial remainder queries.

The distinction of models is essential. The input to the original question promises the *exact* power $(1+X)^n$. The alternative row constructed below is a different polynomial. This theorem limits certificates that use only the indicated constraints. It gives no lower bound on algorithms with access to the exact power structure.

## 1. A finite example

Let $n=512$, $N=391=23\cdot17$ and $A(T)=(1-T)(1-T^2)(1-T^3)$. Add to $F=(1+X)^n$ the ordinary polynomial

$$
       357(1+X)^6 X^{253}\left(A(X^{23})+A(X^{-23})\right).
$$

The result is symmetric, strictly log-concave and positive with the same endpoints. The integer coefficient sums in every residue class for periods $1,2,3$ are unchanged. All the adjacent relations $(j+1)f_{j+1}=(n-j)f_j$ hold modulo $391$. Even the residue-class sums weighted by $\binom{j}{t}$, $0\le t\le22$, are unchanged modulo $391$. The center moves from $187$ to zero modulo $391$. Its square changes from nonzero to zero.

The construction below also gives an example with $N=6835$, $n=8192$. The two rows agree when evaluated on **every matrix over $\mathbb Z/6835$ of sizes one, two and three**. Their central residues are $0$ and $4101$, with different square-zero decisions.

## 2. A family with almost linearly growing matrix dimension

There exist infinitely many $b$-bit odd semiprimes $N=pq$ with $n=2^b$, $\log_2 p\sim(\log_2 b)^2$ and
$$
                      L\sim b/(\log_2 b)^2
$$
having the following property. Fix any polynomial budget in $b$. After specifying any collection of positive periods with multiplicities of total cost $\sum m e_m$ within that budget, and any monic integer polynomial moduli of total degree within the same budget, there is a positive strictly log-concave palindromic integer row $G$ of degree $n$ with endpoints one, satisfying all of the following.

* The central coefficients of $G$ and $F=(1+X)^n$ have opposite answers to $N\mid [X^{n/2}]F\, [X^{n/2}]F$, with the same row used twice.
* Their exact integer remainders modulo $(1-X^m)^{e_m}$ agree for every selected period, as do their remainders modulo the selected monic polynomials over $\mathbb Z/N$. The exact wrapped congruences include exact total mass by adding period one. For each measured period, class sums with binomial weights of every order below $p$ agree modulo $N$.
* Their evaluations coincide on every square matrix of dimension at most $L$ over $\mathbb Z/N$.
* For each $0\le j<p$ the polynomial $G$ satisfies the full identity
$$
         (1+X)^j\,\partial^{[j]}G=\binom nj G \pmod N,              \tag{1}
$$
where $\partial^{[j]}X^a=\binom aj X^{a-j}$ is the Hasse derivative.

The matrix assertion holds irrespective of the selection of the other queries. For adaptive queries in the specified classes, take the transcript on $F$ and then construct $G$ for that transcript. Identical previous replies force identical subsequent choices for a deterministic procedure.

### Selecting the primes

Start with any sufficiently large odd prime $p$ of bit length $s$. Put $b_0=\lceil2^{\sqrt{s}}\rceil$. Some $b$ from $b_0$ through $b_0+s$ has $u=\lfloor2^b/p\rfloor$ even. Indeed if each next quotient is odd, the positive distance of the previous remainder from $p$ doubles at every step. After $s$ doublings it would exceed $p$. Set $n=2^b$, $r=n-up$. Then $r$ is even and $0<r<p$.

Choose a prime
$$
                         n/(p+1)<q<n/p .
$$
For sufficiently large $s$ this follows from [the classical quantitative prime number theorem](https://www.math.leidenuniv.nl/~evertsejh/ant16-1.pdf#page=3). At $x=n/p$ the interval length is $x/(p+1)$, so the logarithmic integral increment is at least $x/((p+1)\log x)$. The error $O(x\exp(-c\sqrt{\log x}))$ is smaller because $\log p=O((\log b)^2)$. Then $n/2<pq<n$ and $\lfloor n/q\rfloor=p$ is odd, so $q\mid\binom n{n/2}$ by the first carry alone.

### A perturbation preserving the derivative identities

For a polynomial $A$ with $A(0)=1$ and $\deg A<u/2$ put
$$
 H(X)=\lambda(1+X)^r X^{pu/2}\left(A(X^p)+A(X^{-p})\right),\qquad
                          G=F+H .                                \tag{2}
$$
Take $0\le\lambda<N$ divisible by $q$. The negative powers disappear and the endpoints are undisturbed. The coefficient at the center of $H$ is $2\lambda\binom r{r/2}$, since all other translates are at least $p$ away. Its multiplier of $\lambda$ is a unit at $p$. Choose the new central value at $p$ to be zero if it was nonzero, and one otherwise. At $q$ it stays zero. As $N$ is squarefree this flips the required answer.

Modulo $p$, all terms other than $(1+X)^r$ in (2) form a polynomial in $X^p$. Substitution $X\mapsto X+Z$ shows this factor has no positive powers of $Z$ below $p$. Hence (1) for $H$ follows from $\binom nj=\binom rj\bmod p$ at $j<p$. At $q$ the entire perturbation vanishes. This proves (1) for $G$.

### Making the perturbation invisible

Take $L=\lfloor(b-3s)/s\rfloor$. Include in $A(T)$ the product
$$
                   \prod_{a=1}^L (1-T^{p^a-1}).                  \tag{3}
$$
At any nonzero element of degree $a\le L$ over $\mathbb F_p$ the corresponding factor in $A(X^p)$ and in $A(X^{-p})$ vanishes with multiplicity at least $p$. At zero the shift in (2) leaves multiplicity at least $p$. Since $p>L$, every monic polynomial over $\mathbb F_p$ of degree at most $L$ divides $H$. Apply Cayley–Hamilton after reduction to the prime fields. At $q$ every coefficient of $H$ already vanishes. This proves the simultaneous matrix assertion.

For the exact wrapped constraints include $\prod_m(1-T^m)^{e_m}$ in $A$. Both translates in (2) have the required factors over the integers. Modulo $p$ their multiplicities increase by at least a factor $p$. Applying Hasse derivatives up to order $p-1$, then multiplying by $X^j$ and reducing modulo $X^m-1$, proves the weighted assertion.

For any extra monic modulus $W$, over $\mathbb F_p$ write $W=X^a W_0$ with $W_0(0)\ne0$. Include $W_0(T)$ and its reciprocal $T^{\deg W_0}W_0(T^{-1})$ in $A$, normalizing their product to have constant term one and lifting residues by integers in $[0,p-1]$. Both translated terms vanish modulo $W_0$ by Frobenius. The shift handles $X^a$, since $a$ has polynomial size.

### Preserving positivity and strict log-concavity

The total degree of (3) is at most $2p^L\le 2n/2^{3s}$. All additional degree is polynomial in $b$. Thus $p\deg A=o(n)$ and $r=o(n)$. The support of $H$ lies in $[n/4,3n/4]$ for large $b$. Its coefficient magnitudes are at most $2N\,2^r\|A\|_1=2^{o(n)}$. Indeed (3) contributes at most $2^L$ in 1-norm, the wrap factors at most $2^{\sum e_m}$, and the normalized extra factors have total log norm polynomial in $b$.

In the affected range and one neighbor to either side, each true coefficient is at least $2^{c n}$ for some fixed $c>0$ by $\binom nk\ge(n/k)^k$ and symmetry. The relative perturbations are exponentially small there. The true ratios $F_j^2/(F_{j-1}F_{j+1})=(j+1)(n-j+1)/(j(n-j))$ exceed one by at least $1/n$. Thus the perturbed row remains strictly log-concave and positive. Symmetry follows from (2).

## 3. An upper limit within this model

This dimension is close to the largest possible for the chosen primes and derivative constraints. Suppose a difference $H$ of degree at most $n$ satisfies (1) modulo $p$, including $j=1$. In the coordinate $Y=1+X$ the first identity reads $YH'=nH$. Only exponents congruent to $r$ modulo $p$ survive. Thus $H=(1+X)^r B(X^p)$ over $\mathbb F_p$, with $\deg B\le u$.

If all matrix evaluations through dimension $a$ agree over $\mathbb Z/N$, then $H$ vanishes at every element of $\mathbb F_{p^a}$, by lifting the matrices of multiplication by those elements. Away from $-1$, the factor $(1+X)^r$ is nonzero. The $p$-power map is a permutation. Therefore $u<p^a-1$ forces $B=0$. The threshold in dimension is at most $\lfloor\log_p(u+1)\rfloor+1$. Our lower construction and this upper bound have asymptotic ratio one. No optimal additive gap is claimed.

## 4. Finite checks

[The twelve constructions](matrix-perturbations.csv) include the period-only example and eleven with simultaneous matrix agreement. We checked the two exact integer rows for endpoints, symmetry, positivity, mass, all neighboring strict inequalities and period sums. We checked 94 polynomial identities over the composite rings, counting order zero. For matrix agreement we verified zero remainder of the difference modulo $\prod_{a=1}^L(X^{p^a}-X)$ over $\mathbb F_p$ and coefficient vanishing at $q$. Every irreducible of degree $e\le L$ appears at least $\lfloor L/e\rfloor$ times in that product. This verifies all matrix sizes simultaneously. The small examples use direct checks of the degree and shape conditions in place of asymptotic parameter choices.
