# Constructing the missing relation from the orbits

Research derivation • 14 December 2026

**Proposed two-stage reconstruction theorem.** Assume the measurements of [note 184](184-cm-directions.md). Given the input $N$, the public data of that note and no factorization, a proper divisor can be recovered in deterministic polynomial bit time. The trace of Frobenius does not have to be given or drawn from a short list.

The argument uses one short polynomial in the plane. A common problem with this type of lattice is that every short equation might describe the same curve. Here **one curve is enough**. Its intersection with *fresh* multiplicative groups becomes thin, except for translates of subtori. Those exceptional components have an independent solution by valuations. The two stages need very different prime sizes.

## 1. A statement about lists in a quadratic ring

Let $K=\mathbb Q(\omega)$ be a fixed imaginary quadratic field with integral basis $1,\omega$. Suppose $N$ has a proper prime divisor $p$ and a split prime element $\pi=x+y\omega$ with $\pi\bar\pi=p$. In particular $\pi$ and $\bar\pi$ generate distinct prime ideals. There is a known constant $c_K$ with $|x|,|y|\le c_K\sqrt N$.

For every sufficiently large dyadic $R$ suppose we can obtain groups $H_r\le(\mathbb F_r^\times)^2$ for a collection of split primes in $[R/2,R]$ with
$$
 \sum_r\log r\ge \delta R,\qquad |H_r|\le C r,\qquad
        (x+c_r y,x+c'_r y)\in H_r,                                    \tag{1}
$$
where $c_r,c'_r$ are the two distinct reductions of $\omega$, $C,\delta>0$ are fixed, and the cost is polynomial in $R,b$ with $b=\operatorname{bitlength}(N)$. A proper split during construction also suffices. The scale needed below is polynomial in $b$. We may use a consistent polynomial list of branches if one branch satisfies the promises. This is the meaning of the density condition in note 184.

For a particular $r$ the oracle need only give a list contained in a bounded number of cosets of groups of size $\le Cr$ **if it also supplies those cosets**. The estimates below add over the cosets. For simplicity we prove the single-group form.

## 2. Force one polynomial, with the reduction cost included

Let $R$ be dyadic of order $(b+1)^4$, and write $M=\prod r$ over the first block. Trial divide at the auxiliary primes first. Use all monomials through total degree $d$, where $n=\binom{d+2}{2}$ is at least $2CR$ and at most $4CR$ for sufficiently large $R$. We can take $d+1$ a multiple of $2k$ for any fixed block length $k$ below. Let $B$ be an integer bound for $|x|,|y|$ as above.

Take the integral coefficient lattice of polynomials $P(X,Y)$ with
$$
             P(X,Y)=0\bmod r
   \quad\text{whenever}\quad (X+c_r Y,X+c'_r Y)\in H_r .
$$
The conditions are linear in the coefficients. The coordinate map is invertible. If the evaluation rank is $t_r$, then $t_r\le |H_r|\le n/2$. The index is exactly $\prod r^{t_r}$ by the Chinese remainder theorem. A lattice basis is obtained by modular linear algebra and integer normal form. For example lift the modular kernel vectors separately using CRT idempotents and adjoin $M$ times the standard basis. Scale the coefficient of $X^iY^j$ by $B^{i+j}$. The resulting lattice $\Lambda$ satisfies
$$
                    (\det\Lambda)^{1/n}\le B^d M^{1/2}.              \tag{2}
$$

Here plain LLL with its usual bound need not be enough. Use the following established consequence of slide reduction. For each **fixed** $\epsilon>0$, in deterministic polynomial time one may find a nonzero vector of Euclidean length at most
$$
                        \exp(\epsilon n)(\det\Lambda)^{1/n}
$$
for sufficiently large dimensions divisible by a suitable fixed $k$. For the precise bounds see [*Slide reduction, successive minima and several applications*, Theorem 3.11](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7B1717F774FB9F345A7688715997FEDA/S0004972713000257a.pdf#page=12) and [Li and Nguyen on computing a slide-reduced basis](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CB62F4DF842A1A687A498FD5A4B38580/S1461157014000333a.pdf#page=5). In the first-vector bound take a fixed reduction parameter and use $\gamma_i\le i$ for Hermite constants. The log loss relative to the first minimum is $O(n\log k/k+\log k)$, and the first minimum is at most $\sqrt n(\det\Lambda)^{1/n}$. Choose $k$ sufficiently large and fixed. The exact shortest-vector calls in bounded dimension have polynomial bit cost. No availability of a polynomial-time exact shortest-vector oracle at rank $n$ is assumed.

Take $\epsilon<\delta/(32C)$. The log of the scaled one-norm of the resulting polynomial is at most
$$
     \tfrac12\log n+\epsilon n+d\log B+\tfrac12\log M <\log M
$$
for large $b$, since $d=O(\sqrt R)$ and $\sqrt R\,b=o(R)$. At the true point every selected $r$ divides the evaluation. Hence $P(x,y)=0$ over the integers. The bound is verifiable from the returned row, independently of the asymptotic estimate. All involved ranks, degrees and bit lengths are polynomial. The finitely many small input lengths are harmless. Equivalently increase the first block until the stated certificate holds, subject to the fixed polynomial bounds.

## 3. When a whole multiplicative translate is a component

Change variables over $K$ to $U=X+\omega Y,V=X+\bar\omega Y$. The resulting nonzero polynomial $Q(U,V)$ vanishes at $(\pi,\bar\pi)$. Remove powers of $U,V$, which never vanish there. The following operation handles every geometrically irreducible component in the two-dimensional torus defined by
$$
                         U^a V^b=\theta                             \tag{3}
$$
with coprime integers $a,b$ and $\theta\ne0$. In this section only, $b$ in an exponent pair denotes an integer coordinate.

If the desired point lies on (3), then $\theta=\pi^a\bar\pi^b$ belongs to $K$. It can be found among a polynomial list. To see this, enumerate primitive directions of differences of support exponents, up to sign. For each direction group the monomials along parallel lines. Write each line as one monomial times a univariate polynomial in $T=U^a V^b$, starting at its first exponent in that direction. The gcd over $K$ of these univariate polynomials contains all common nonzero roots. In fact extending the primitive direction to a unimodular basis of the exponent lattice proves that $T-\theta$ divides the Laurent polynomial precisely when every line polynomial vanishes at $\theta$. The finite support gives only polynomially many directions. A component of the form (3) indeed produces at least one pair of support points in its direction, since a singleton line would make the common root impossible.

List all roots in $K$ by univariate polynomial factorization, or take the product with the coefficient conjugate, factor over $\mathbb Q$, and test the linear and quadratic factors for roots in $K$. If $a+b\ne0$, the field norm of $\theta$ is $p^{a+b}$. Test the exact integer root of the norm or its reciprocal and verify divisibility of $N$. For $a+b=0$, primitivity gives $(1,-1)$ up to sign. The least positive ordinary integer $m$ with $m\theta\in\mathcal O_K$ equals $p$. Indeed $\pi$ and $\bar\pi$ are coprime, so divisibility of $m$ by the denominator prime ideal is necessary and sufficient. Its intersection with $\mathbb Z$ is $(p)$. Compute $m$ as the least common multiple of the two coordinate denominators. These tests also work when other, spurious roots are present.

If no factor was found, remove every binomial component, including algebraic conjugates. For example factor $Q$ over $K$, discard an irreducible factor if its support lies on one affine line, and retain the others. This is valid since any geometric binomial factor has a Galois orbit of parallel binomials, whose product up to a monomial is defined over $K$ and has collinear support. Conversely a collinear Laurent polynomial splits into binomials over the algebraic closure. Polynomial-time factorization in two variables is available by [*Factoring Multivariate Polynomials over Algebraic Number Fields*](https://epubs.siam.org/doi/10.1137/0216040). One may instead strip the full univariate gcd along each direction by exact division in the Laurent ring. The surviving polynomial $Q_0$ still contains the true point on a correct branch. Clear denominators. Degrees and bit lengths remain polynomial.

## 4. Reduction at fresh primes

Only polynomially many rational primes can create a binomial component in the torus after reduction. Here is an effective version, avoiding a generic smoothness or irreducibility assertion. Exclude the primes dividing the norm of any nonzero coefficient, so the support does not change. For each primitive support direction the line polynomials now have gcd one in $K[T]$ by the previous step. Construct a Bézout identity with a nonzero algebraic integer on the right after clearing denominators. Exclude primes dividing its norm. The remaining reduced polynomials have no common root, even over the algebraic closure. This excludes every possible binomial component in both reductions. Degrees in each univariate system, numbers of directions and coefficient lengths are polynomial. Bézout coefficients of polynomial bit length follow by solving the coefficient linear system with degrees bounded by the sum of the degrees, then clearing denominators using minors. Thus the product of all the excluded norms has polynomial bit length. It need not be factored.

Let $f$ be a surviving reduction at $r$ of degree at most $d_0$, the degree of $Q_0$. Put
$$
              S=H_r\cap\{f=0\},\qquad m=|S|.
$$
The next estimate also works on a coset of $H_r$ since all its ratios lie in $H_r$.

**Intersection bound.** For any such reduction,
$$
               m\le 2d_0^4+d_0\sqrt{|H_r|}.                        \tag{4}
$$
Over the algebraic closure consider the distinct irreducible torus components. There are at most $d_0$. Every component has support differences spanning rank two, since rank one would imply a binomial. Two independent differences give two monomial equations satisfied by every diagonal scaling stabilizing the component. Indeed translating scales coefficients, and two defining irreducible polynomials of the same component in the torus differ by a scalar and a monomial. The support is unchanged, so the monomial shift is zero. The number of stabilizing scalings is at most the absolute determinant of the differences by Smith normal form, hence at most $2d_0^2$. This upper bound still holds if the characteristic divides the determinant.

For any ordered pair of components, the scalings mapping one to the other are empty or a coset of such a stabilizer. Therefore at most $2d_0^4$ scalings make $f$ and its translate share a component. For these ratios there are at most $m$ pairs in $S^2$ per ratio. For all other ratios [Bézout's theorem](https://people.maths.ox.ac.uk/hitchin/files/LectureNotes/Algebraic_curves/algebraiccurves2009.pdf#page=37) bounds the pair count by $d_0^2$ after discarding any coordinate axes. Equivalently use the [plane curve theorem in these notes](https://orbilu.uni.lu/bitstream/10993/29845/1/curves.pdf#page=49). Thus $m^2\le 2d_0^4 m+d_0^2|H_r|$, implying (4). The line calculation of [note 179](179-trace-sidon.md) is the simplest case.

## 5. Recover the norm in one variable

In a new, much larger dyadic block $[R'/2,R']$, discard primes dividing the excluded norms. These remove no more than the log of the product of those norms from the log weight. Take $R'$ large enough to keep at least $\delta R'/2$ weight. Enumerate
$$
               A_r=\{uv:(u,v)\in H_r,\ f(u,v)=0\}.
$$
The sets contain $p\bmod r$, and $|A_r|\le 2d_0^4+d_0\sqrt{C R'}$. Thus
$$
          \sum_r\frac{\log r}{|A_r|}
            \ge \frac{\delta R'/2}{2d_0^4+d_0\sqrt{C R'}} .
$$
A polynomially large $R'$ makes this exceed $2\log N$. It can be found by doubling using the explicit bounds, with $R'>2R$. A wrong branch with an empty list can be discarded. The [single-variable listing proof](104-residue-trees.md) now recovers $p$ using one-digit trees and dyadic intervals. Check proper divisibility. All stages have polynomial bit complexity for fixed parameters. The method never needs two algebraically independent lattice outputs.

## 6. Consequences and scope

Combined with note 184, this gives the following proposed improvement over [note 171](171-effective-exponents.md). If $p-1\mid FW$ and $F\le p^D$ for a fixed $D$, with $W$ explicitly factored and both of polynomial bit length, **one split prime factor $p$ in a fixed class number one imaginary quadratic field suffices for deterministic polynomial time**. This statement allows arbitrary cofactors, repeated factors and a polynomial list of public pairs. It includes, for instance, $F=N-1$ with $W$ the product of $b$th powers of the primes through $b^A$, if the large-prime part of $p-1$ divides $N-1$ and $p\ge N^{1/D}$.

In particular for $N=pq$, $p<q$, $p-1\mid q-1$, preliminary small-base tests either split or give $N<p^3$ by [note 162, section 4](162-linked-characters.md). Use $F=N-1,W=1$. This replaces the growing exponent by a constant when $p$ splits in any of the nine listed fields, for example for every $p=1\bmod4$. These primes need not have a prescribed elliptic trace or have smooth $p-1$.

There is a precise residual class. Away from the nine ramified supports, the nine quadratic characters of discriminants $-4,-8,-3,-7,-11,-19,-43,-67,-163$ are independent by the Chinese remainder theorem, including the two independent signs modulo 8. All nine can simultaneously be negative. This class has prime density $1/512$ by the prime number theorem for fixed progressions. That is a density among potential primes alone, **not a success probability on residual products**. In particular a failure of the earlier small-base tests can bias the distribution. There is no polynomial claim here for the all-inert progression case. Arbitrary composites still require a general source of useful arithmetic readings.

## 7. Component checks and limitations

The [plane census](plane-orbits.csv) tested all 2,140 cyclic subgroups over the ten primes $13\le r\le100$ with $r=1\bmod4$. For four non-binomial curves, including a reducible one, the largest intersection observed had eight points. For $U=V$ and $UV=1$ the maximum was 96. Each exceptional example contained 84 entire cyclic groups counting the trivial groups across primes. This is why the special handling in section 3 is necessary.

These are research derivations with exhaustive small component checks, not an independently refereed proof or a full input-only implementation. The practical sizes of the uniform lists and reduction block may be prohibitive. The next verification target is the combined curve construction and second-prime reconstruction on actual arithmetic data.

## 8. A finite test of the two stages together

The [four reconstructions](plane-recovery.csv) test the deduction from supplied groups to an integer factor. Using held-out Gaussian coordinates for generating the data, we supplied the entire cyclic subgroup generated by the two residues at each prime. That is stronger information than the general preimage (2) of note 184 can promise. The decoder received unordered groups, $N$, and the promise that the target is the smaller factor. It used none of the coordinates or exponents of the generators.

With degree 14 and 120 monomials, ordinary LLL gave a strict scaled norm certificate in all four examples. Every resulting polynomial was checked at **every** member of every first-block group used. For the fresh primes 2017 and 2029, the four pairs of unfiltered group sizes were $(672,1014),(672,2028),(2016,2028),(2016,507)$. Direct evaluation left $(2,2),(3,2),(3,2),(3,3)$ possible norms. In these small cases the product of the two fresh primes exceeds the upper bound on the target, so at most nine CRT trials replaced the general list decoder. They recovered $101,229,401,10009$, respectively.

This checks the two scales together on small data. In particular one can use the reduced polynomial even when its coefficients have little immediately recognizable meaning. These runs did not instantiate the large uniform kernel tests, slide reduction or the binomial cleanup. The [replay instructions](REPLAY.md) give the construction, validation and exact polynomial hash convention.

## 9. Checking the uncovered signs

All 512 patterns occur among the 41,500 primes strictly between 163 and 500,000. The [70 all-inert examples](inert-controls.csv) include $3167,8543,14423$. For each such $p$ we took the first prime $q=1+t(p-1)$ with $t\ge2$. In this particular batch the gcd with $2^{N-1}-1$ split 60 products, and the gcd with $3^{N-1}-1$ split the remaining ten. These are exact small controls. The absence of a field covered by section 6 is real. Even in that class a hard input for the entire method has to escape other tests too. This computation does not bound the least successful base in general.
