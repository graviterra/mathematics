# Computing the averages from the integer by grouping whole prime powers

Research derivation • 15 December 2026

This is a deterministic calculation of the original [directional averages](194-direction-contrast.md) from the integer and the public coordinates. It needs no known factorization, supplied response bits, random lifts or prime-distribution hypothesis. The cost bound is $\widetilde O(N^{1/4})$ times polynomial factors in the bit length and coordinate parameters. **The bound is exponential in bit length.** The value of the calculation here is that the averages have an explicit arithmetic implementation, with a precise description of the remaining long sum. This is not a speed record for factoring. For comparison, the classical polynomial product and evaluation method is developed in [Costa and Harvey](https://www.ams.org/mcom/2014-83-285/S0025-5718-2013-02707-X/S0025-5718-2013-02707-X.pdf), and [Hittmeir](https://www.sciencedirect.com/science/article/pii/S0022314X23000574) discusses the faster general factoring route. A faster general factorization algorithm can of course be used to evaluate the averages afterwards.

## 1. Exact integer encoding

Use $k=2$ or 3 distinct prime coordinates with squarefree conductor coprime to $N$, each with a surjective additive log to $\mathbb F_\ell$ for the same prime $\ell$. Write $L(d)$ for their vector at $d$ and $z$ for a coefficient vector. Define the integer mass
$$
     H_z=\prod_{p^e\parallel N,\ z\cdot L(p)=0}p^e .
$$
For $\ell$ above the multiplicities this is exactly $2^{W_J(z)}$ of note 194. We use prime labels for the definition, so the implementation of $H_z$ also works outside that restriction. One must not replace the labels by prime-power labels if an exponent is divisible by $\ell$.

The unconditioned mean of $W_J$ is the logarithm of $\prod_z H_z$ divided by $\ell^k$. For a nonzero vector $w$ write $\Pi_w=\prod_{z\cdot w=0}H_z$ and $\Pi=\prod_z H_z$. Then
$$
   \frac{\Pi_w^\ell}{\Pi}=T_w^{\ell^{k-1}(\ell-1)},\qquad
   T_w=\prod_{\substack{p^e\parallel N\\L(p)\ne0,\ L(p)\in\mathbb F_\ell w}} p^e .
$$
Indeed a row that is zero contributes everywhere and cancels. A nonzero row contributes at $\ell^{k-1}$ positions in the full space. On the plane it contributes at $\ell^{k-1}$ positions if proportional, $\ell^{k-2}$ otherwise. This proves the displayed identity without any row independence assumption. The desired contrast is $(1-1/\ell)\log_2 T_w$. The quotient and the integer root give an exact encoding. The separate conditional mean is $\log_2\Pi_w/\ell^{k-1}$. All products have polynomial bit length in the charged parameters. Since $H_0=N$ and $H_z$ is unchanged by scaling $z$ by a nonzero scalar, only the normalized projective representatives need to be computed.

## 2. An exact polynomial for each query

For a nonzero $z$, discard the coordinates with zero coefficient and let $f$ be the product of the remaining conductor primes. Take $\zeta$ primitive of order $f$ and the periods
$$
       \theta_j=\sum_{a\in(\mathbb Z/f)^\times,\ z\cdot L(a)=j}\zeta^a ,
       \qquad F_z(T)=\prod_{j\in\mathbb F_\ell}(T-\theta_j).
$$
The integer polynomial $F_z$ is computable from public data. The periods form a Galois orbit and are distinct by the primitive-power basis for squarefree conductors, giving irreducibility in characteristic zero. For one prime the primitive powers form the usual power basis multiplied by $\zeta$. For several primes the tensor products give the primitive powers by CRT and the product of the degrees. The same argument gives a basis of the cyclotomic algebra after reduction at every $p\nmid f$. One may also obtain the integral basis change directly from the tensor product: the component roots are powers of $\zeta$, and their integer algebra contains $\zeta$ by Bézout.

**Root test.** For every prime $p\mid N$, the polynomial $F_z$ has a root in $\mathbb F_p$ if and only if $z\cdot L(p)=0$. If the character vanishes, Frobenius fixes every period. Otherwise it permutes the periods in a single cycle of prime length. A rational value would force them all equal at one primitive root. Every other primitive root permutes the list, so they would be equal on every component. This contradicts the basis property. In particular a collision of reduced conjugates cannot create a false root at a miss. No discriminant exclusion is needed at hits.

For an explicit integer construction let $H(X)$ sum the monomials of the zero coset, and let $c_{j,i}$ be the coefficients of $H(X)^j\bmod(X^f-1)$. Then
$$
       \sum_{a\in\mathbb F_\ell}\theta_a^j
        =\frac{\ell}{\varphi(f)}
           \sum_{i=0}^{f-1}c_{j,i}
                \prod_{r\mid f}\begin{cases}r-1&r\mid i,\\-1&r\nmid i.\end{cases}
$$
This sums over the primitive roots using CRT and then divides by the orbit multiplicity. Newton identities over the integers give $F_z$ from $1\le j\le\ell$. The calculation is polynomial in the conductor and order. It avoids division by possibly nonunits modulo $N$.

## 3. Certifying saturation by consecutive intervals

For a length $L$ and $i=0,\ldots,\ell$ form
$$
 D_{z,i}=\operatorname{sat}_N\left(\gcd\left(N,\prod_{iL\le x<(i+1)L} F_z(x)\right)\right),
$$
where saturation replaces a positive valuation by its full value in $N$. Repeatedly taking the gcd of its square with $N$ until stable does this in logarithmically many steps in the bit length. All $D_{z,i}$ divide $H_z$.

Set
$$
       U_z=\operatorname{lcm}_i D_{z,i},\quad
       C=\operatorname{lcm}_z\gcd_i D_{z,i},\quad M=N/C .
$$
There are two complementary bounds.

* If $p\le L$, at least one normalized projective $z$ is perpendicular to $L(p)$ since the dimension is at least two. Every interval contains a representative of a root for that $z$. Consequently $p^e\mid C$. Also $p^e\mid U_z$ at **every** hit for that prime.
* If $p>(\ell+1)L$, the $\ell+1$ intervals are disjoint modulo $p$. No fixed monic polynomial of degree $\ell$ can have a root in every one of them. Hence $p\nmid C$.

In the intervening range a hit is always seen in the union of the intervals, regardless of whether it enters $C$. Thus **every** prime power in $C$ has correct membership in every $U_z$. This also holds for composites with repeated prime factors. The upper bound is the crucial safeguard against treating an isolated small representative at a very large prime as a guarantee of coverage.

When $L\ge\lfloor\sqrt N\rfloor$, $M$ is either 1 or a single prime, since its prime factors all exceed $L$. For any shorter length it suffices to verify this condition independently. In both cases
$$
            H_z=\operatorname{lcm}\big(U_z,\ M^{[\,z\cdot L(M)=0\,]}\big).
$$
Here $L(M)$ denotes the vector of coordinate logs, while an interval length without an argument is a scalar. With $M=1$ the last term is always one. A prime-power remainder can also be handled by testing its base prime. For a composite remainder one can recurse on that remainder if it has decreased, or increase the length. The proof gives a public stopping certificate. Every quantity up to this point is computable from $N$ and the coordinate system. The internal gcds can themselves disclose individual prime factors in some instances.

## 4. Blocking the products

Set $C_0=\lfloor\sqrt N\rfloor$ or a smaller trial budget. Take $B=\max(1,\lfloor\sqrt{C_0/\ell}\rfloor)$, $K=\lceil C_0/B\rceil$, $L=BK$. For each $z$ form
$$
          A_z(T)=\prod_{j=0}^{B-1} F_z(T+j)\bmod N.
$$
Evaluate at $T=Bi$ for $0\le i<(\ell+1)K$. Multiply consecutive groups of $K$ outputs modulo $N$ and take the indicated gcds. The degree is $\ell B$. Product trees and a remainder tree of monic divisors take quasi-linear polynomial arithmetic in $\ell B+(\ell+1)K$ up to logarithms. Monic division works over this ring by reversal and unit-series inversion. Fast convolution may be carried out by packing integers with sufficient headroom for the coefficient sums. This gives the stated cost since there are $1+\ell+\cdots+\ell^{k-1}$ projective points. No step requires a table of candidate factors.

There is a simpler comparator. Saturate the product of the integers $1$ through at least $\lfloor\sqrt N\rfloor$ by the same block algorithm. This collects all sufficiently small prime factors, potentially including a larger one due to rounding. Use the same scalar range or a longer range for the period products, intersect the two supports, and test the remaining single prime by its labels. If the two block lengths round differently, any prime in the scalar range beyond the period range needs attention. Section 5 specifies the comparator and the rounding issue explicitly.

## 5. What ran without the input factors

The [direct calculation](interval-masses.csv) used order 5 at 11, 31 and 41. Each input supplied the integer alone to the measurement procedure. It formed all 31 degree-five period polynomials, used six disjoint intervals per direction, and produced all 31 integer masses. The sorted coordinate conventions and generation rules are in the [replay guide](REPLAY.md). Verification subsequently used the prime-power lists. All 434 normalized directions of the 14 inputs agreed, both for $H_z$ and for the integer encoding of $T_w$. This includes two examples containing 683, whose vector is zero at all three coordinates. It contributes to every $H_z$ and to none of the $T_w$. In the largest test $N=281632785520061$ has 49 bits, $B=1832$, $K=9161$, and each interval has length 16,782,952.

At $79523=281\cdot283$ both rows give one projective direction. All 186 saturated window gcds were 1 or $N$. The prime powers remained together and the nontrivial mass was recovered. On the distinct example $100900007063$, the confirmed part was 1009, and the automatically remaining prime 100000007 contributed by its public label. Many other cases returned proper factors in the gcds. These examples distinguish computing the grouped masses from a guarantee that individual factors are always exposed.

For [the scalar comparator](linear-masses.csv) the initial factorial tree uses blocks $B_s,K_s$ at degree one. To avoid a possible shortfall due to rounding, the period tree uses $B_s K_s$ as its requested length before its own round-up. The original trial used $C_0$ for both requests and happened to agree on these data, but those two roundings need not be ordered in general. The corrected version regenerated all the same mass digests. The scalar product itself often splits two-prime inputs and is absent from the direct calculation.

For [the short run](short-masses.csv) take $C_0=b^2$. Ten inputs had a certified answer. Four had a composite remainder and remain unresolved at this budget. On the 41- and 49-bit examples every sampled window returned 1. Guessing zero log mass everywhere would have missed eleven of the 31 projective queries on each. The stopping certificate avoided those wrong answers. [Note 197](197-power-probes.md) examines the attempt to reach more roots using large modular powers.

**Remaining cost.** A sufficient improvement would be a polynomial-bit-cost procedure for the *support*, even without the product's exact value, of the polynomial products in section 3 at the long length. This is a precise capability required by this implementation. Its necessity for every possible algorithm is not asserted.
