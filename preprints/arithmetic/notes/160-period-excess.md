# How many period tests can fail together?

Research derivation • 14 December 2026

There is an alternative to constructing the large family of [note 158](158-growing-periods.md). At almost every prime order in a sufficiently long batch a single period can suffice. The exceptional orders compete for distinct factors of one integer. With a few shifted periods the sum of their degrees is also bounded.

## 1. The integer controlling a false pass

Let $v$ be prime, let $E\ge1$ be the public exponent in $Z^{E+1}=Z$, and define
$$
       g=\gcd(E,v-1),\qquad
       D_m(v)=\frac{\gcd(E,v^m-1)}{g},\qquad
       S_m(v)=1+v+\cdots+v^{m-1}.
$$
Inside $\mathbb F_{v^m}^\times$, the $E$-th roots of unity form a cyclic group of size $gD_m(v)$. Its intersection with $\mathbb F_v^\times$ has size $g$. Thus this subgroup occupies exactly $D_m(v)$ cosets of the base-field units. This is the entire space available for products passing the power test after quotienting out ordinary scalars.

Suppose $m$ is prime and $v$ acts nontrivially on the corresponding cyclic quotient of order $m$. Take an invariant period whose orbit sums form a basis as in [note 159, section 4](159-finite-periods.md). Its value $\alpha$ at a primitive root has degree exactly $m$ over $\mathbb F_v$. In fact the one-orbit argument in [note 158, section 2](158-growing-periods.md) identifies invariant reductions with their values. A period moved by the action cannot evaluate into the base field. The same reasoning works for any element moved by this prime-order action, including the first certificate element of note 159. The four nonzero coefficients there distinguish it from every constant vector at the odd primes of the experiment.

If $D_m(v)=1$, this period must fail the power test. If $v-1\mid E$ then it passes on the identity class, so in this situation a single period decides membership at $v$. The formula for $D_m(v)$ uses the hidden prime. A solver need not know which orders are exceptional when it tries the entire list and checks every proposed divisor.

## 2. Distinct orders draw on disjoint factors

By cancellation or by prime valuations,
$$
                  D_m(v)\mid E/g,\qquad D_m(v)\mid S_m(v).
$$
For coprime positive integers $m,n$, $S_m(v)$ and $S_n(v)$ are coprime. A prime dividing both would have $v$ of order dividing both $m$ and $n$, so $v=1$ modulo that prime. Then the prime would divide both $m$ and $n$. Consequently for every set $\mathcal L$ of distinct prime indices
$$
                  \boxed{\prod_{m\in\mathcal L}D_m(v)\mid E/g.}     \tag{1}
$$
A prime divisor of $S_m(v)$ for prime $m$ is either $m$ itself or one modulo $m$, by the same order argument. Therefore any false pass at index $m$ outside the identity class requires $D_m(v)\ge m$. The product of all such distinct indices is at most $E/g$. This last assertion is a numerical inequality. The indices themselves need not divide $E$.

For $N=pq$ and $E=N-1$ the entire collection is identical at the two primes,
$$
                     D_m(p)=D_m(q)\quad\text{for every }m .
$$
Indeed $pq=1\bmod E$, so $p^m-1$ and $q^m-1$ have identical gcd with $E$ by multiplication by a unit. This includes $m=1$ in the denominator. The identity does not use the progression assumption.

## 3. Charging a family of shifts to each order

Suppose all $J$ tests $(\alpha+c)^{E+1}=\alpha+c$ pass at $v$, for $J$ distinct constants modulo $v$ and $\alpha$ of degree $m>1$. None of the translates is zero. Take products of exactly $m-1$ of these translates with repetition allowed. Different multisets give different cosets modulo $\mathbb F_v^\times$. Otherwise two monic polynomials of degree $m-1$ evaluated at $\alpha$ would differ by a nonzero base-field scalar factor. Subtract after accounting for the scalar. The degree is below $m$, so this polynomial is zero identically. The leading term forces the scalar to be one and unique factorization gives the same multiset. Thus
$$
                       D_m(v)\ge \binom{J+m-2}{m-1}.               \tag{2}
$$
If a failure occurs at several characters of the same order, charge the order only once. Multiplying (2) over the distinct offending orders costs at most $E/g$ by (1).

For example let $m\le b^C$, $J=b^A$ with fixed integers $A>C\ge1$, and trial divide through $J$ first. For every missed prime order $m$ the right side is at least $(J/(m-1))^{m-1}\ge b^{(A-C)(m-1)}$. It follows that
$$
            \sum_{\text{missed }m}(m-1)
                 \le \frac{\log_2(E/g)}{(A-C)\log_2 b}.             \tag{3}
$$
This proves a deterministic split criterion. Suppose $p,q\mid N$, $p-1\mid E$ and the tested period lists include a character trivial at $p$ and nontrivial at $q$ for each of a set of prime orders. If the product of their right sides in (2) exceeds $E/\gcd(E,q-1)$, some shift splits $N$. Replacing the denominator by one gives a weaker public threshold. The algorithm simply tries the tests. At $p$ the entire shifted list passes, and (1) forces a failure at $q$. The estimate also applies when $E$ is too large for the particular fixed dimension chosen in note 158, and requires no auxiliary prime labels.

## 4. Checks, including actual failures

The [excess table](period-excess.csv) uses 55 products, both primes and fourteen prime orders per prime. Exactly 121 of the 1,540 values exceeded one. These are possible exceptions, not observed false passes. The 110 products of the fourteen values divided the corresponding budgets in every case. The two lists were identical at the two primes on each of the eleven inputs with $E=N-1$. At all twenty order-131 certified inputs $D_{131}(q)=1$, independently explaining the success of the first element. The finite product certificate is a second guarantee.

For an adversarial check I selected exponents so that the unshifted period would pass at a nonidentity class. The [eleven failed tests](period-faults.csv) use five small semiprimes. At $N=19127=617\cdot31$ a single exponent caused false passes at orders 3, 5 and 11. Their excesses were 331, 190861 and 1372689189433. The first successful integer shifts were 3, 3 and 1 respectively. On every one of the eleven checks the unshifted gcd was the whole input, and one of the shifts 1 through 3 gave the designated prime. The [replay guide](REPLAY.md) explains how the reference factors were used to construct the exponents.

Failure of one period can therefore be real. The three-shift observation is empirical, and (2) does not give a universal three-shift guarantee. More importantly, the arguments still rely on one side of the test passing and the existence of a character with different behavior at the other prime. Neither is supplied for all inputs.
