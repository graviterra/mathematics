# Reconstructing a factor from linked character directions

Research derivation • 14 December 2026

One missing step in [note 158](158-growing-periods.md) was the scalar multiplying a vector of character values. There is a way to share all the unknown scalars for many different conductors. It gives the following two results.

* Given only $N=pq$ with distinct odd primes $p<q$ and $p-1\mid q-1$, the factorization and hence every coefficient decision can be computed deterministically in $b^{O(\log\log b)}$ bit time, where $b$ is the bit length of $N$. This covers the exceptional inputs left by the density result of [note 113](113-order-profiles.md).
* For any fixed $D$, a given $E>0$ with $p-1\mid E$ and $E+1\le p^D$ at one proper prime divisor of a composite $N$ suffices for a deterministic proper split in that same time bound. No condition on the action at a second prime is needed. Only the positive integer $E$ is required, without its factorization. A polynomial list containing such an exponent works as well.

[Note 163](163-scalar-lift.md) gives a polynomial-time consequence using a smaller set of conductors. It handles a worst-case range of progression multipliers growing faster than any fixed polynomial in $b$. Neither time bound establishes the universal polynomial-time predicate.

## 1. From zero readings to one unknown exponent

Take a squarefree integer $K\ge2$. Use the odd primes $r$ with $r-1\mid K$, or any subset, and put
$$
                   M=\prod_r r .
$$
Check gcds of the conductors with the input first. On the surviving branch, for each prime $\ell\mid K$ and every selected $r$ with $\ell\mid r-1$ choose a surjective homomorphism
$$
       f_{r,\ell}:(\mathbb Z/r)^\times\longrightarrow\mathbb F_\ell
$$
to the additive group. For example, raise to power $(r-1)/\ell$ and take the discrete logarithm inside the group of order $\ell$, using a full table of that small group. The combined map for a single $r$ is an isomorphism to the product of the additive groups, by cyclicity and squarefreeness of $r-1$.

Suppose we can test whether $f_{r,\ell}(p)=0$ and whether
$$
           f_{r,\ell}(p)-u f_{s,\ell}(p)=0
$$
for any two different conductors at that order and $u\in\mathbb F_\ell^\times$, or obtain a proper split along the way. Pair tests use conductor $rs$. We will also allow a set of ignored prime orders. Let $A$ be their product, with $A=1$ when none are ignored.

For each retained order, find a nonzero reference coordinate if one exists. Divide the vector by that coordinate using the pair tests. A zero vector stays zero. Let $d_{r,\ell}$ be the resulting normalized entries. For a nonzero vector there is one unknown multiplier $z_\ell\in\mathbb F_\ell^\times$, the reference value, with
$$
                 f_{r,\ell}(p)=z_\ell d_{r,\ell}\quad\text{for all } r.
$$
Let $U$ be the product of orders with a retained nonzero vector. Construct $B$ modulo $M$ by prescribing
$$
       f_{r,\ell}(B)=
       \begin{cases}
          A d_{r,\ell}&\text{at retained orders},\\
          0&\text{at ignored orders}.
       \end{cases}
$$
An exhaustive search among the units at each $r$ followed by the Chinese remainder theorem suffices. The order of $B$ is $U$, since each nonzero block has order $\ell$ and $\ell\nmid A$ there. The same theorem applied to the unknown $z_\ell$ gives one $z$ modulo $U$ with
$$
             \boxed{p^A\equiv B^z\bmod M,\qquad \gcd(z,U)=1.}       \tag{1}
$$
For $U=1$ use the singleton list containing one. In general the list has $\varphi(U)\le K$ possibilities. We do not multiply a separate list size for each conductor. When $M>N^A$, the least nonnegative residue for the correct choice is exactly $p^A$. Test for exact integer $A$th roots and verify divisibility. For $A=1$ much smaller $M$ can work with the additional integer argument of note 163.

A weaker statement follows even if we have no membership algorithm. If at some retained order the vectors at two primes are not proportional in the direction required by the kernel implications of note 158, a tested relation holds only at the first prime. The reconstruction above addresses the harder branch on which those implications have produced no split.

## 2. Obtaining the readings when one exponent is available

Fix $D\ge1$. Give the algorithm $N,E$ with a proper prime divisor $p$ satisfying $p-1\mid E$ and $E+1\le p^D$. Take $A$ to be the product of all prime orders below $32D+128$ dividing $K$. It is bounded by an absolute constant depending on $D$. We can discard even the order-two readings. The power $p^A$ removes their effect at every conductor simultaneously.

For every remaining character or paired character apply the construction of [note 158, sections 1–4 and 6](158-growing-periods.md) with $T=E+1$. Here are the scale details since the conductors may exceed a polynomial in $b$. Set $b'=\max(b,(K+1)^2,2)$ and $Y=(b')^{16}$. This bounds the conductor by $b'$ and the bit length of $p$ by $b'$. Use $32D+128$ independent period sums and $Y^{4D+8}$ auxiliary primes. The prime progression bound there has exponent at most $6(4D+8+1/2)$ in $Y$ before the absolute constant, below $32D+128$. Collisions of the short coefficient vectors and pruning therefore give $J\ge Y^{4D+7}$ separately labeled elements of conjugate bound $Y^{3/2}$ for sufficiently large $b'$. Every search has cost polynomial in $b'$ for fixed $D$. The small-prime trial division through $Y^{100}$ is included. On the surviving branch
$$
   k=\left\lfloor\frac{\log p}{2\log Y}\right\rfloor,\qquad
   2Y^{3k/2}<p,\qquad
   \binom Jk\ge (J/k)^k>p^D .
$$
Indeed $k\le b'\le Y^{1/4}$ and $k\ge0.49\log p/\log Y$. The value of $k$ is needed only for the proof. The finite number of small scales can be covered by direct trial division when the stated construction checks fail.

If the character is zero at $p$, every tested element reduces componentwise into the base field and passes the power equation there. If the character is nonzero, the class at $p$ generates the prime-order quotient. The one-orbit root count of note 158 forces a failure at $p$. The use of the same prime for both implications is essential. For each test take a joint gcd with $N$ of the coefficients of $\alpha^{E+1}-\alpha$. A proper divisor ends the calculation. Otherwise all the gcds equal $N$ precisely when the character is zero at $p$. This is still true when $N$ has repeated factors. An equation that holds only modulo $p$ and fails at a higher power can itself split the input.

Thus (1) can be used in time polynomial in $b,K$ and the bit length of $E$. An unpromised exponent need not give consistent readings. On inconsistency, or if the integer reconstruction fails, continue to the next candidate. Every reported divisor is checked directly.

## 3. Choosing enough linked conductors

[Adleman, Pomerance and Rumely, *On distinguishing prime numbers from composite numbers*, Proposition 10, p. 201](https://math.dartmouth.edu/~carlp/PDF/paper37.pdf#page=29) prove that for some positive absolute constant $c$, for every $x>10$ there is a squarefree $K<x^2$ for which
$$
              \#\{r\text{ prime}:r-1\mid K\}>
                 \exp(c\log x/\log\log x).
$$
This is the specific distribution result needed in the argument. With $x=\exp(C\log b\log\log b)$ for a sufficiently large constant $C$, the lower bound exceeds $b^2$ for all sufficiently large $b$. Even after dropping the prime 2, their product $M$ exceeds $N^A$ since $A$ is bounded for fixed $D$.

The algorithm can enumerate squarefree $K$ in increasing order, checking the product condition with the corresponding $A$, until it succeeds. For each $K$, trial division through $K+1$ suffices to form the list. We do not need numerical knowledge of $c$. The search and the subsequent computation are polynomial in $b$ and the first successful $K$, giving $b^{O(\log\log b)}$ bit time. The stronger test $M>2^{Ab}$ permits a choice independent of all the bits except input length, at the cost of a possibly larger conductor list.

This proves the second result above. In particular, if *all* prime divisors of an input meet the exponent condition with the same $E,D$, one may reuse the same exponent on all composite descendants. Primality checks and at most $b$ splittings give the complete factorization. This applies, for example, to a squarefree composite with all $p-1\mid N-1$ and all $p\ge N^{1/D}$. The size assumption matters here.

## 4. A result from the product alone

Suppose $N=pq$ with $p<q$ distinct odd primes and $p-1\mid q-1$. Take $E=N-1$. First use the ordinary small-prime checks of [note 111, section 2](111-order-agreement.md) and trial division, with the fixed base cutoff large enough for the generated subgroup modulo $q$ to have size greater than $q^{3/4}$. This is a polynomial calculation. If no split is found, every tested base passes at $q$ since it passes at $p$. Their subgroup has order dividing
$$
              \gcd(q-1,N-1)=\gcd(q-1,p-1)=p-1.
$$
Thus $p>q^{3/4}$ and $N<p^3$. Apply sections 1–3 with $D=3$. The two prime factors now give every target decision by base-prime carries as in [note 01](01-signatures.md). This covers the whole progression family in the stated time with no density exception. The promise is used to prove success. Each proposed factor still receives an unconditional divisibility check.

## 5. The remaining growth rate

This bound is close to polynomial in its exponent but the exponent is unbounded. A polynomial bound on $K$ cannot yield $M>N$ by the exact strategy of section 3 for every $b$. For $K\le b^C$ the number of allowed primes is at most the number of divisors of $K$, which for squarefree $K$ equals $2^{\omega(K)}$. A product of $h$ different primes is at least $(h+1)!$, so $h=O_C(\log b/\log\log b)$. Hence
$$
                 \log M\le 2^{O_C(\log b/\log\log b)}\log(b^C+1)
                           =b^{o(1)} .
$$
This concerns the full-residue lifting rule alone. Note 163 uses the shorter residue even where this rule fails.

The general $E$-based argument does not prove that every input has a suitable exponent on a public short list. Also, if $E$ has large bit length relative to the particular hidden prime, discarding all small orders by a bounded $A$ need not work. We have not shown a deterministic polynomial-time algorithm for arbitrary composites. The arguments are research derivations. The use of the prime distribution theorem and the growth rate follows the APR method. No claim of priority or formal verification is made.
