# How much of an input can survive the tests of small bases?

Research derivation • 14 December 2026

For each prime $v$ above a cutoff $Y$, keep just the list

$$
   w_v(z)=\nu_2(\operatorname{ord}_v z),\qquad z\le Y\ \text{prime}.
$$

A block of primes with the same list can resist repeated halving of a common annihilating exponent. How many integers can be assembled entirely from such blocks of size at least two? Counting the **product** of the blocks controls what remains after partial factorizations. It avoids treating the resulting factors as random integers.

Write $b$ for the original bit length, fix an integer $A\ge100$, set $Y=b^A$, and take $b$ sufficiently large in terms of $A$. The exponents of $b$ in this argument are for complexity guarantees. They would make very expensive search limits.

## 1. Uniform count

Let $\mathcal U_b$ consist of integers $u>1$ with all prime factors above $Y$ such that **every** prime in the support has another distinct prime in that support with the same list. Multiplicities are unrestricted. For every $1\le L\le b$,

$$
              \#\{u\in\mathcal U_b:u\le2^L\}\le 2^{20L/A}.            \tag{1}
$$

Write $U(N)$ for the product of the full prime powers in all nonsingleton classes of primes above $Y$ dividing $N$, with empty product one. If $N$ is uniform among $b$-bit integers and $Z>1$,

$$
       \Pr[U(N)\ge Z]\ll \max(Y^2,Z)^{-1+20/A}.                     \tag{2}
$$

Indeed $U>1$ implies $U\in\mathcal U_b$ and $U>Y^2$. Each candidate $u$ divides at most a $2/u$ fraction of the inputs. Sum (1) on the dyadic intervals ending at $2^L$ above the lower limit, including the interval containing it. The geometric sum gives (2).

These bounds refer to *all* integers, including ones for which we do not know how to produce a useful exponent. They also control any adaptive calculation leaving a divisor in $\mathcal U_b$.

## 2. Few moduli can realize prescribed signs

For each odd prime $z\le Y$ prescribe an arbitrary sign $\epsilon_z$. Let $A\log_2 b\le l\le2b$ be integral, $T=2^l$ and $K=T^2$. There are at most

$$
                   14\cdot 2^{6l/A}                               \tag{3}
$$

odd squarefree $1<m\le T$ with $\chi_m(z)=(z/m)=\epsilon_z$ for all these primes. Here $(z/m)$ denotes the Jacobi symbol. This is a large sieve argument. For background see [Rudnick's lectures on the large sieve and least quadratic nonresidues](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/LargeSieve1.pdf#page=1). We include the estimate to specify its uniformity in the prescribed signs.

Take $k=\lceil 2l/(A\log_2 b)\rceil$ and $V=2^{2l/k}$. Then $k\le3l/(A\log_2 b)\le b$, and $b^{2A/3}\le V\le Y$. Products of $k$ distinct odd primes through $V$ are distinct by unique factorization, and all are at most $K$. Their number $B$ satisfies

$$
     B=\binom{\pi(V)-1}{k}\ge(V/b^2)^k\ge 2^{(2-6/A)l}.
$$

Indeed $\pi(V)-1\gg V/\log V$ by the elementary binomial argument in [note 111](111-order-agreement.md), so $(\pi(V)-1)/k\ge V/b^2$ for large $b$. Define $a_n$ to be the product of the signs of the primes in such a product $n$, and zero otherwise. At every matching $m$ we have $\sum_n a_n\chi_m(n)=B$.

For completeness let $f(x)=\sum_{n\le K}a_n\exp(2\pi i n x)$. All distinct reduced fractions of denominators $m\le T$ have circular distance at least $1/K$. Use disjoint arcs of length $1/K$ centered on them. The value of $|f|^2$ at each center is bounded by its arc average plus the integral of its absolute derivative on the arc. Thus, by Parseval and Cauchy–Schwarz,

$$
 \sum_{m\le T}\sum_{u\bmod m}^{*}|f(u/m)|^2
 \le K\int_0^1 |f|^2+2\|f\|_2\|f'\|_2
 \le(1+4\pi)KB.
$$

The star sums over units. At an odd prime the additive Fourier transform of the Legendre symbol vanishes at zero, equals the symbol times a single constant at units by substitution, and that constant has magnitude the square root of the prime by Parseval. The Chinese remainder theorem multiplies these transforms up to unit rescalings of their frequencies. Hence for odd squarefree $m$ the corresponding transform is $\tau_m\chi_m(n)$ with $|\tau_m|=\sqrt m$, including zero at nonunits. Expanding the weighted evaluations of $f$ and applying Cauchy–Schwarz gives

$$
 \left|\sum_n a_n\chi_m(n)\right|^2
       \le\frac{\varphi(m)}{m}\sum_{u\bmod m}^{*}|f(u/m)|^2.
$$

Every matching modulus costs $B^2$ in the sum, proving (3). The long products in this proof are never constructed by the factoring procedure.

## 3. The first pair and all its companions

Write $a_v=\nu_2(v-1)$. By cyclicity, $(z/v)=-1$ exactly when $w_v(z)=a_v$. Suppose distinct primes $p,q$ of lengths $l_p,l_q$ have the same list.

* When $a_p=a_q$, the squarefree product $pq$ has all signs positive. Apply (3) with $l=l_p+l_q$. Each product gives at most two ordered pairs.
* When $a_p>a_q$, every listed base is a square at $p$ because $w_p(z)=w_q(z)\le a_q$. Apply (3) first to $p$. Once $p$ and $a_q$ are fixed, the entire sign pattern at $q$ is specified. Apply (3) again. Interchange the primes for the other inequality.

In both cases there are at most $2\cdot14^2\cdot2^{6(l_p+l_q)/A}$ ordered pairs for the fixed lengths and fixed $a$ values. Every further prime in the same class has its signs prescribed by the first prime's list and the new $a$ value. Use (3) for each.

To count $u$, order its $r$ distinct primes by contiguous classes. We can overcount by choosing all lengths $l_v$, multiplicities and $a_v$ in $[1,b]$, with a boundary bit per slot. Here $r\le L/(A\log_2 b)$ and $\sum l_v\le L+r$. The first-pair factors of two cost at most $2^r$ over all groups. For each $r$ the total is bounded by

$$
                 (56 b^3)^r\,2^{6(L+r)/A}.
$$

There are at most $b$ possible values of $r$. The count is zero below $2A\log_2 b$. Otherwise the displayed estimate, using $56 b^3\le b^4$ for large $b$, gives (1) with room to spare.

## 4. What can actually be computed?

Trial divide through $Y$ and recognize primes and prime powers separately. At a composite residual $m$ having at least two distinct primes, consider a public positive exponent $E$ of polynomial bit length. A **hit** means that there is one prime $p\mid m$ at which $z^E=1$ for every listed base. In particular $p-1\mid E$ suffices.

Use $D=mE$, and for each base take

$$
      \gcd(m,z^{D/2^j}-1),\qquad 0\le j\le\nu_2(D).
$$

All powers are computed modulo $m$. For $v^e\parallel m$ the kernel of the reduction of units to the prime field has order $v^{e-1}$. The odd part of every tested exponent includes this factor. Thus every gcd includes either the whole $v^e$ or none of it. If a hit occurs and there is no split at $j=0$, every prime sees every base killed by $D$. The largest successful $j$ at $v$ then equals $\nu_2(D)-w_v(z)$. Failure to split anywhere means the entire residual has one list. When all primes are hit, refinement by all these gcds gives precisely the list classes.

At each node try any polynomial list of exponents computed in polynomial time. Split whenever possible and recurse. In the absence of a split, distinguish two outcomes.

1. If some exponent passes all the full-power tests modulo the residual, this residual is certified to have a common list. Collect it in a product $U'$.
2. Otherwise the exponent search failed there. The bounds on $U'$ make no assertion about the size of these other residuals.

Here $U'$ is one or a member of $\mathcal U_b$, and divides $U(N)$. There are at most $b$ prime leaves counted with multiplicity, and all computation has polynomial bit cost. If the search guarantees one hit at every unresolved node, only the first outcome can occur. A polynomially small $U'$ can also be handled by trial division. Every fully factored input gives the original decisions by [the carry rule](01-signatures.md).

For example, on $b$-bit rough inputs with a common full exponent for all prime factors, the number that remain **entirely unsplit** despite having at least two distinct primes is at most $2^{20b/A}$. Taking $A$ large makes this exponent arbitrarily small. This does not by itself bound the relative failure frequency inside an arbitrary sparse promise.

## 5. A family with a relative guarantee from the input alone

Take all $N=pq\le X$ with odd primes $p<q$ and $p-1\mid q-1$. The choice $E=N-1$ always hits $p$. Trial division or the gcd tests factor all but $O_A(X^{20/A})$ such inputs, by summing (1) over bit lengths. The algorithm does not need to recognize the promise.

This family has at least $\gg X^{1/(L_0+1)}/\log X$ members for an absolute constant $L_0$. Indeed [Linnik's theorem, stated by Xylouris on page 65](https://www.impan.pl/shop/publication/transaction/download/product/83078#page=1), gives a prime $q\equiv1\bmod 2(p-1)$ below $C(2(p-1))^{L_0}$. This progression ensures $q>p$. Take primes $p$ up to a sufficiently small constant times $X^{1/(L_0+1)}$. Distinct smaller primes give different products. The elementary prime count gives the lower bound. Restricting $p$ to exceed $(\log_2 X+1)^A$ retains this order of magnitude. Thus choosing $20/A<1/(L_0+1)$ proves a vanishing relative failure fraction even on the rough part of this family.

There is no analogous guarantee here that $N-1$ hits a prime of every semiprime. The unresolved task includes producing hits.

## 6. Checks

[The block census](profile-blocks.csv) compares the partitions given by gcd refinement against independent local lists for 1,253,428 eligible input and cutoff pairs, over ten cutoffs and odd inputs through 500,000. The exponent used for this check was **constructed from the factorization**. Of the pairs, 58,045 had a single unresolved block, 93,901 split only partially, and 1,101,482 finished. At cutoff 29, four inputs survived intact. At cutoff 37 no eligible residual survived. There were 8,650 single-block cases with unequal $a_v$ values, so the two cases in section 3 both matter. These small cutoffs test the algebra and bookkeeping. They do not simulate the asymptotic constants.
