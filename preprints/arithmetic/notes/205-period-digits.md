# One complete rational sum exposes different local periods by its carries

Research derivation • 15 December 2026

The [local position problem](204-lifted-positions.md) has a version with no variable interval endpoint, no target-dependent promise, no interpolation and no large precision returned by the supplier. The argument uses the **change** in a count when the modulus and the length grow together. The two need to stay linked. The answer to a complete sum at one modulus can encode several counts simultaneously.

**Result.** A polynomial-time supplier of the unshifted sum below suffices for expected polynomial-time classical factorization, and therefore for the [averages](196-interval-masses.md). With shifted targets allowed, the reduction is deterministic. The latter supplier is stronger and would also recover discrete logarithms on known cyclic subgroups. The sum itself remains unevaluated in polynomial time here.

## 1. A well-defined scalar

For $M>1$, units $a,t\bmod M$, and $E=M^{\operatorname{bitlength}(M)+2}$ put
$$
 \mathcal C_M(a,t)=\sum_{j=1}^{M}
               \frac{M}{M+t^E-a^{Ej}}\pmod M.                       \tag{1}
$$
The convention is rational cancellation before reduction, for each term individually. The unshifted case means $t=1$. Neither the exact huge powers nor a factorization are needed to evaluate a **term**.

For $p^e\parallel M$ and a unit $u$, if $u^E=1\bmod p$ then $u^E=1\bmod p^{2e}$. Indeed the order modulo $p$ divides $E$ and is coprime to $p$. The remaining factor in the exponent contains at least $p^{2e}$, which suffices by the binomial theorem or the order of the principal units. Apply this to $u=a^j/t$. At a match the denominator has valuation exactly $e$ and the fraction is 1 modulo $p^e$. Otherwise the denominator is a unit at $p$ and the fraction is zero there. In particular it cannot be exactly zero as an integer denominator. Equivalently compute $y=M+[t^E]_{M^2}-[a^{Ej}]_{M^2}$, divide $y$ and $M$ by their gcd and invert the reduced denominator modulo $M$. The result is independent of integer representatives.

In each component $\mathcal C$ counts exactly the matching positions. Let $d$ be the part of $\operatorname{ord}_p(a)$ supported on primes **not dividing** $M$. Raising to $E$ removes the other prime powers completely because $\operatorname{ord}_p(a)<M$. Thus
$$
 \mathcal C_M(a,1)=\lfloor M/d\rfloor \pmod {p^e}.                   \tag{2}
$$
This definition distinguishes componentwise counts from the number of positions meeting at least one prime. A single returned integer contains the former, mixed by the Chinese remainder theorem.

## 2. The carry gives an independently addressable local digit

Remove factors 2 and 3 from $N$. Let $b$ denote its bit length. For $r=2,3$ and $i\ge1$, take $M_i=r^iN$ and reduce the returned sum modulo $N$. Lift an input unit $a$ to a unit modulo $M_i$ by adding $N$ if necessary to avoid divisibility by $r$. Use the same convention for $t$. At each original prime the order $d_{p,r}$ remaining after removal of all primes dividing $rN$ stays fixed as $i$ varies.

For $F_i=[\mathcal C_{M_i}(a,1)]_N$, form
$$
 D_i=[F_{i+1}-rF_i]_N.
$$
At every $p^e\parallel N$ this equals
$$
 \left\lfloor r^{i+1}N/d_{p,r}\right\rfloor
           -r\left\lfloor r^i N/d_{p,r}\right\rfloor
             \in\{0,\ldots,r-1\}\pmod {p^e}.                       \tag{3}
$$
These are exactly the base-$r$ digits of the fractional part of $rN/d_{p,r}$ starting at $i=1$. A returned $D_i$ outside the digit alphabet must encode at least two distinct digits. The gcds $\gcd(N,D_i-k)$ for $0\le k<r$ separate their full prime powers because all primes in $N$ exceed the digit differences.

If $2b+3$ successive digits are common, use the closest rational of denominator at most $N$ to the truncated fraction. The truncation error is below $1/(2N^2)$, and distinct reduced rationals in that range differ by at least $1/N^2$. Continued fractions suffice. Its reduced denominator is precisely $d_{p,r}$ because this order is coprime to $rN$. A zero fraction has denominator one. Thus each radix either splits or recovers the common remaining order.

## 3. Putting back the omitted prime powers

On the common branch the lcm $D$ of the two recovered orders is the part of every local order coprime to $N$. The two radices remove different primes outside $N$. At the **smallest** prime $p_0\mid N$, every divisor of $p_0-1$ is coprime to $N$. Therefore $\gcd(N,a^D-1)>1$. A proper answer splits. A full answer proves that every local order, and the order modulo $N$, is exactly $D$, including in the presence of repeated factors. Indeed each local order is a multiple of $D$, and now also divides it.

This last gcd avoids any need to know the smallest prime or the multiplicities. It is indispensable when a larger prime has an order divisible by a smaller prime of $N$. For example at $205$ and $a=2$ the common restored candidate is 4. The gcd at that exponent is 5.

For randomized splitting, test a uniform random unit and the successive halvings of the recovered even order until reaching its odd part. Distinct valuations of the orders at any two primes force a split here if none occurred earlier. The independent 2-primary orders of random units disagree with probability at least one half as in [note 206](206-gaussian-digits.md). Primes and perfect powers may be handled first. This gives the claimed expected bound with the unshifted supplier alone.

## 4. A deterministic route with shifted targets

Use the small prime bases of [note 190, section 3](190-sparse-returns.md), through $b^8$, after removing such divisors and handling bounded lengths directly. If none of the order tests split, combine the common orders into a unit $g$ of common order $D$ equal to their lcm. For two units of orders $R,S$, put $L=\operatorname{lcm}(R,S)$, $C=\gcd(L,(L/R)^b)$ and $J=L/C$. Then $C\mid S$, $J\mid R$, and the product of the respective powers $R/J$ and $S/C$ has order $L$ at every prime. No factorization of the orders is needed. In particular $\gcd(D,N)=1$.

For each original prime base $\beta$ and each $p\mid N$ there is a unique $j_p\in[1,D]$ with $g^{j_p}=\beta\bmod p$, since a finite field has a unique subgroup of each available order. Write $d=D/r^{\nu_r(D)}$. If $d=1$ this projection carries no information. Otherwise choose $i\ge1$ so that $w=[r^i N]_d$ satisfies
$$
                         \min(w,d-w)\ge d/(2r).
$$
This takes $O(b)$ steps. Outside the central interval the distance to the nearest endpoint multiplies by $r$ on the next step, since before multiplication it is less than $d/(2r)$. The initial distance is at least one.

Query (1) at base $g$ and target $\beta g^{-s}$ for an integer $s$, lifting representatives as above. Subtract $\lfloor M_i/d\rfloor$. At every original prime the result is the bit
$$
           [j_p\bmod d\ \text{is in }s+1,\ldots,s+w\bmod d].
$$
Indeed the surviving order is $d$ and the window is the final partial period. Different bits give an immediate split. Otherwise all positions remain in a common candidate interval. Use the shorter of the window and its complement, of length $k\ge d/(2r)$. Test consecutive blocks of length $k$ to isolate a common interval of length at most $k$, including a possible untested tail. On that interval a translate of the shorter window can select any desired prefix by placing its final point at the end of the prefix. No wraparound reaches the complementary part of the candidate interval because $k\le d/2$. Bisect. This costs $O(r+\log d)$ queries. The two projected orders have lcm $D$, so agreement in both identifies a common exponent modulo $D$.

If all bases had common exponents, every small base would lie in one cyclic subgroup of size $D\le p-1$ modulo the product of the two smallest distinct prime factors $p<q$. But products of $k=\lfloor\log_{b^8}(p^2)\rfloor$ distinct small prime bases give more than $p$ different integers below $pq$, by the smooth-product estimate in note 190. This contradicts the subgroup size. Hence some test splits. Recursion gives a deterministic polynomial reduction. The same interval recovery, at a known prime larger than three with a known subgroup order, would also recover a discrete logarithm. This extra strength is a reason to keep the unshifted goal separate.

## 5. Audits and a failed parameter choice

At $79523$, $a=2$ and $r=2$, direct evaluation at $159046$ and $318092$ returned 48380 and 215904, respectively. The second projects to 56858. The difference $56858-2\cdot48380$ is 39621 modulo $79523$. Its gcd with the input is 281 and subtracting one gives gcd 283. This used 477,138 terms. See [the full scans](period-full.csv).

The first experimental version used $E=M^2$. This suffices for the individual fraction to project at the required precision, but can fail to remove an entire prime power in the local order. At $N=85,r=2,a=3$ the order at 17 is 16. At $i=1$ the exponent $170^2$ removes only four from that order. At $i=2$ it removes all sixteen. There is no fixed denominator for this digit stream. Equation (1) corrects the exponent.

* [Digit census](period-digits.csv) compared all 59,552 digits of 2,536 streams on 375 composite inputs with independent local orders. In 2,247 streams a digit differed. There were 272 independent full-sum checks.
* [Shift tests](period-shifts.csv) included 3,226 targets on seven constructed pairs. All 442 equal positions were recovered and all 2,784 unequal pairs split. Five extra full scans checked the shifted calculation.
* [Splitting checks](period-splits.csv) gave proper divisors on 21 inputs in 270 count calls. This is an input-selected test set. The result is a first split for each input, with no extrapolation of runtime.

The main experimental supplier enumerated a cycle of powers modulo $N^2$ and used complete periods followed by a prefix. It performed no input factorization to generate the counts, but a cycle can still have exponential length. The theorem reduces the unknown computation to **one fixed complete-sum formula**. It does not supply a polynomial procedure for that formula.
