# A second Frobenius coordinate without a prescribed trace

Research derivation • 14 December 2026

In [note 179](179-trace-sidon.md) a known trace cut a multiplicative orbit down to a small list. Here the trace can be entirely unknown. This note supplies the orbit. [Note 185](185-plane-recovery.md) constructs the missing curve from the measurements themselves. Combining the results gives a proposed polynomial bound on a substantial subfamily of the [growing-exponent problem](162-linked-characters.md).

## 1. Hypotheses and conclusion

Fix an imaginary quadratic field $K$ of class number one, integral basis $1,\omega$ and a rational elliptic curve $E$ with complex multiplication by its full ring $\mathcal O$. All data about this fixed curve are constants. For example $K=\mathbb Q(i)$ and $E:y^2=x^3-x$ work, with $[i]\,(x,y)=(-x,iy)$. The [class number one table](https://www.math.canterbury.ac.nz/~j.booher/expos/class_number_one.pdf#page=16) supplies rational invariants for discriminants $-3,-4,-7,-8,-11,-19,-43,-67,-163$.

Let $N$ be composite of bit length $b$. Suppose one unknown prime $p\mid N$ splits in $K$, and there are public positive integers $F,W$ of polynomial bit length, with $W$ factored, such that
$$
                     p-1\mid FW,\qquad F\le p^D                         \tag{1}
$$
for fixed integer $D\ge1$. There is no condition on the other prime factors. A polynomial list of pairs containing a correct pair suffices.

**Measurement theorem.** There is a positive-density supply of auxiliary split primes $r$ with the following property. For every polynomially bounded search range of such primes, a deterministic polynomial-time algorithm either splits $N$ or provides a bounded number of branches including one on which a **single** algebraic integer $\pi=x+y\omega$ of norm $p$ satisfies
$$
                  (\pi\bmod\mathfrak r,\ \bar\pi\bmod\mathfrak r)
                              \in H_r\ \le(\mathbb F_r^\times)^2,
                   \qquad |H_r|\le C r.                               \tag{2}
$$
Here $\mathfrak r$ is one chosen place above $r$, $C$ is fixed, and the groups are explicit. With an unknown prime size one may first try the $O(b)$ possible dyadic scales. The bounded branch count is per scale. Bad guesses can be ignored when no divisor is verified.

The gain is a joint restriction on **two** bounded integers. Neither axis has to have a small projection. At this stage the product of the coordinates can still take every nonzero residue. The next note explains why this nevertheless suffices.

## 2. The torsion algebra

The following are the elliptic-curve inputs. See [Sutherland on endomorphism algebras](https://math.mit.edu/classes/18.783/2023/LectureNotes13.pdf) and [on CM reduction](https://math.mit.edu/classes/18.783/2023/LectureNotes21.pdf). Work outside the fixed bad characteristics and the discriminant. All endomorphisms of the chosen model are defined over $K$ since in characteristic zero their differentials distinguish them and belong to $K$. Fix rational maps for $[\omega]$ once. Alternatively one can find them for this fixed curve by enumerating rational maps over $K$ and checking the curve equation, origin and differential. On a smooth projective elliptic curve a nonconstant self-map fixing the origin is a group homomorphism. Only fixed preprocessing is involved.

At a split prime $p$, choose one reduction of $\omega$. Frobenius commutes with the reduced CM action. The centralizer of a quadratic field in a quaternion algebra is that same field, and the commutative case is immediate. Thus Frobenius belongs to $K$ and is an algebraic integer $\pi$ of norm $p$ by its characteristic polynomial. It lies in the maximal order, and acts by the reduction of this CM endomorphism. Equivalently, at an inert good prime $L$ the Frobenius conjugates $[\omega]$ to $[\bar\omega]$. It anticommutes with their nonzero difference. Conjugating Frobenius by this difference preserves its characteristic polynomial and changes its sign, so the trace is zero and the square is $[-L]$. We use the latter fact to produce small auxiliary reduction fields.

At split $r$ choose a root $c$ of the minimal polynomial of $\omega$ modulo $r$ and call the other root $c'$. Take ordered pairs of nonzero points $P,Q$ on the two respective eigenlines of $[\omega]$ on $E[r]$. These lines have dimension one each since the characteristic polynomial has distinct roots. The pairs form a torsor for $G=(\mathbb F_r^\times)^2$, acting by independent scalar multiplication. At the chosen reduction at $p$ the Frobenius action on pairs is translation by
$$
                        g=(x+cy,x+c'y).
$$
These are (2) in the same residue field.

Over the input use the base $(\mathbb Z/N)[Z]/(\operatorname{minpoly}_\omega)$, and the two eigenconditions in the torsion algebra. Use the affine division polynomial and finite free algebra operations of [note 179, section 5](179-trace-sidon.md). The fixed nontrivial endomorphism has fixed degree, so for sufficiently large $r$ its kernel avoids nonzero $r$-torsion. Fixed denominators and bad characteristics are handled first. The product and all orbit algebras have polynomial rank. Keep the **same base component** across all $r$. Refining by idempotents gives at most two nonzero pieces of the quadratic base without a split. Thus conjugation is chosen consistently across all measurements. At other primes it need not be a split base.

For a prime $\ell\mid r-1$ sufficiently large in terms of $D$, we will test the kernel $J$ of every nonzero linear form in the two discrete logarithms modulo $\ell$. The index is $\ell$. Such a kernel contains both copies of the unit group of $\mathcal O$, since the unit orders divide 4 or 6 and $\ell>3$. The desired public decision is $g\in J$. On the $\ell$ orbit labels $G/J$ Frobenius is either trivial or one cycle.

## 3. Small integral functions spanning the label space

A generic power basis of the orbit algebra can cost too much in height. Here is a bounded-height substitute. Write $X(P)$ for the affine coordinate on a fixed integral short model. For a split $r$ consider
$$
                     f(P)=(rX(P))^6.
$$
The values are algebraic integers. For odd $r$ the polynomial for the abscissae has integral coefficients with leading coefficient $r$, so multiplying a root by $r$ gives an algebraic integer. Sixth powers are invariant under units since their action on the short model scales the abscissa by a root of unity of order dividing 6. At every complex embedding $|X(P)|=O_E(r^2)$, by the double pole in the [lattice uniformization](https://math.mit.edu/classes/18.783/2017/LectureNotes15.pdf#page=10) and distance at least a constant times $1/r$ from the lattice. The constants are independent of $r$.

**Spanning lemma.** For all sufficiently large split $r$, the functions $P\mapsto f([a]P)$, with $a$ ranging through the nonzero scalars modulo the CM units, span the functions constant on unit orbits of an eigenline, over $\mathbb C$.

To prove it, the complex lattice is a scalar multiple of $\mathcal O$ since the class number is one. The eigenline is the kernel of a generator $\rho$ of one prime over $r$. Parametrize it by $z/\rho\bmod\mathcal O$, $z\in\mathcal O/\rho$, with $|\rho|=\sqrt r$. In each nonzero residue class choose a shortest representative. For the matrix of translates the row entries are permutations of the values on the unit orbits. Index the columns by inverse scalars so the diagonal is always the orbit of $1/\rho$.

As $r$ increases, the magnitude of a value divided by the magnitude at $1/\rho$ tends to $|z|^{-12}$ for each fixed nonzero $z$, by the Laurent expansion at zero. The same ratio is bounded by $C_E |z|^{-12}$ for all shortest representatives by the global pole bound on a compact fundamental region. Every fixed finite collection of distinct unit orbits remains distinct on reduction for sufficiently large $r$. The limiting off-diagonal row sum divided by the diagonal is therefore
$$
             \sum_{0\ne z\in\mathcal O/\mathcal O^\times,\ |z|>1}|z|^{-12}
             \le \sum_{n\ge2}\tau(n)n^{-6}<1 .
$$
Here the sum is over associate classes of nonzero elements. Ideals of norm $n$ number at most $\tau(n)$ by prime splitting, and $\tau(n)\le n$ suffices for strictness. Dominated convergence follows by extending the finite sums by zero and using the same convergent series. Strict diagonal dominance proves the lemma. One may simply check the required ranks exactly for individual primes, discarding exceptions.

Tensor the two translate families. Average each tensor over $J$ by **summing**, obtaining functions constant on the $\ell$ labels. They span because summing projects onto invariants up to the nonzero scalar $|J|$. There are at most $r^2$ functions, each integral with all conjugate sizes $O_E(r^{38})$. Products and sums here are of algebraic values on torsion points. The large degrees of the corresponding rational functions do not enter the height bound.

## 4. Turning a moving label into a failed power test

This step adapts [note 158](158-growing-periods.md) to the torsion orbit. Put $B_*=D+2$, $u=4B_*+8$, $h=64(u+2)$. Require $\ell\ge h$. Choose a polynomial integer $Y$ so large that $r,b\le Y^{1/200}$ and the preceding conjugate bound is below $Y^{1/3}$, for example a sufficiently large fixed power of $b+r+2$. Include in the public list all integral linear combinations of at most $h$ functions from section 3 with coefficients between $-Y$ and $Y$. This is polynomial for fixed $D$. Height is at most $Y^{3/2}$ for large $Y$. The argument below only needs a sublist, which the solver never has to find.

If $g\in J$, all values reduce into $\mathbb F_p$ and pass $z^{T}=z$ for $p-1\mid T-1$. Suppose $g\notin J$. The labels form one Frobenius orbit, so a product of the listed functions at a single geometric label determines its reductions at all labels by Frobenius. Also the characteristic-zero label set is transitive over $K$. Indeed good prime-to-$p$ torsion and the quotient by $J$ specialize bijectively on geometric points with Frobenius action supplied by a decomposition group. Equivalently, a nontrivial Galois-stable partition into orbits would reduce to distinct invariant subsets at the chosen place, impossible for one cycle. Hence a function defined over $K$ that is nonzero in the label algebra in characteristic zero is nonzero at every label.

Construct $Y^u$ distinct rational primes $L$ with $L=-1\bmod r$ and inert in $K$, each below $Y^{8(u+2)}$. To see this take $m=r|\Delta_K|$, an auxiliary prime $s$ between $2mY^u$ and $4mY^u$, and use residues $mi-1\bmod ms$, $1\le i\le Y^u$. These are distinct units. [The least-prime bound with exponent 6](https://www.impan.pl/shop/publication/transaction/download/product/83078#page=1) gives the claimed sizes for sufficiently large $Y$. The quadratic character of a negative discriminant is odd. Thus the congruence $-1\bmod|\Delta_K|$ ensures inertness. Omit any fixed bad characteristics, increasing the count by a fixed amount if necessary. By section 2 Frobenius squared is identity on $E[r]$ at $L$, since $-L=1\bmod r$. Every label and every coefficient therefore specializes over $\mathbb F_{L^2}$.

Choose any $h$ independent functions from the span in section 3. For each $L$ fix one evaluation at a label in that field. More than $L^2$ vectors with entries from 0 through $Y$ give a collision, producing a nonzero difference $\alpha_L$ in the public list, vanishing at that evaluation. The independence and transitivity assertions ensure its norm over all $\ell$ labels and both conjugate base embeddings is a nonzero rational integer of size at most $Y^{3\ell}$. A foreign prime at which the function vanishes divides this norm. By the bounded-outdegree pruning of note 158 we can retain at least $Y^{u-1}$ labels for large $Y$, with each evaluation killing its own function alone. Hence products of different equal-sized subsets of the selected functions are distinct in characteristic zero.

Trial division through $Y^{100}$ permits assuming $p>Y^{100}$. Take $k=\lfloor\log p/(4\log Y)\rfloor$. A nonzero difference of two products has each conjugate below $2Y^{3k/2}<\sqrt p$. If the products agreed at one label modulo the chosen prime over $p$, they would agree at all $\ell$ labels there. Their difference has absolute norm divisible by $p^\ell$, since the product over the labels is an integer of $K$ divisible by the $\ell$th power of this unramified prime. Its absolute norm is strictly smaller than $p^\ell$, a contradiction. This is why the square root bound is used in place of the full $p$ allowed when both base conjugates are known.

The products give at least
$$
            \binom{\lceil Y^{u-1}\rceil}{k}\ge (Y^{u-1}/k)^k>p^{B_*}
$$
different elements in one field. Here $k\le b\le Y^{1/200}$ and $k\ge0.24\log p/\log Y$. Thus some listed element fails $z^T=z$ whenever $2\le T\le p^{B_*}$. The argument includes zero values. The products are used only for counting.

For (1) run [the simultaneous multiplier descent](171-effective-exponents.md) on the list over each base component, starting with $FW$. Implement a Boolean conjunction by the zero tests and fiber ranks of [note 178, section 5](178-infinitesimal-test.md). The answer is required on a fixed rational base point above $p$. Other components can disagree, in which case the base is refined or a proper gcd extracted. At the correct dyadic scale $S/2<p\le S$, the positive answer requires all initial tests to pass and the final multiplier $a$ to satisfy $a\le S$. On a fixed label set this multiplier divides $(p-1)/\gcd(F,p-1)$ in the rational case. Conversely if the answer is positive, $Fa+1\le p^{D+2}$ and the moving case is excluded. This proves the decision under (1).

## 5. Enough small groups

Use split primes $r$ with $r-1=L_r M_r$ where $L_r$ contains the full powers of primes below $h$, $L_r\le C_0$ for a fixed constant, and $M_r$ is squarefree. For each $\ell\mid M_r$ test all one-dimensional kernels in $\mathbb F_\ell^2$. Their positive answers intersect in the line generated by the two logarithms of $g$, or in zero if both vanish. The preimage $H_r$ of these simultaneous restrictions in $G$ has
$$
                      |H_r|\le L_r^2 M_r\le C_0 r .
$$
Enumeration over $G$ is polynomial. This includes the possibility of trivial directions. No aligned generator is required across different auxiliary primes.

Here are details on the supply. Split primes have density one half among primes by the prime number theorem in fixed progressions. Increase $h$ if needed. For primes $s\ge h$ through $R^{1/4}$, [Brun–Titchmarsh](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem) bounds the count up to $R$ with $s^2\mid r-1$ by $4R/(\varphi(s^2)\log R)$ each. The sum is $O(R/(h\log R))$. For larger $s$ the trivial sum of $R/s^2$ is $O(R^{3/4})$. For the finitely many primes below $h$, choose fixed caps on their valuations so the sum of the densities above the caps is less than $1/32$. Take $C_0$ to be the product of the capped prime powers. Applying these estimates to $[R/2,R]$ leaves $\gg R/\log R$ primes and hence $\gg R$ logarithmic weight. This proves the claimed supply. All constants are fixed independently of the input length. The bounds imply enormous, impractical search costs.

## 6. Checks and scope

In [the local tests](cm-directions.csv) the Gaussian curve was evaluated at four known split primes in extensions of degrees up to 60. Across 24 prime and conductor pairs all 168 kernel tests agreed with direct computation, 38 positive and 130 negative. These used three translations and small prime indices. Five label sets had collisions of unshifted values, which did not prevent these decisions. The tests used known local fields and did not instantiate the large asymptotic lists or an unknown-composite eigenalgebra. The calculations are specified in [the replay guide](REPLAY.md).

The measurement does not require $4p-1$ to be a small discriminant times a square. It uses (1) and **splitting of $p$ in the chosen imaginary quadratic field**. A fixed collection of such fields can miss primes simultaneously. The next proof uses the two-dimensional constraint (2) itself.
