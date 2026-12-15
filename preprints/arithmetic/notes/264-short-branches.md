# A bounded equation with one to three rays per hidden sign choice

Research derivation and exhaustive finite checks • 15 December 2026

There is a way to pose the remaining search without an unknown group order, a smoothness condition, or a question about whether a relation exists. A solution is guaranteed for every input produced by the reduction. The unresolved task is to find **one** such solution efficiently from the visible form alone.

## 1. The public problem

Take a primitive positive definite reduced form
$$
             F(u,v)=a u^2+Buv+c v^2,\qquad 4ac-B^2=M
$$
where $M>3$ is odd and the form class is a square in discriminant $-M$. Given only the form, find integers with
$$
             F(u,v)=w^2,\qquad 0<2w^2<M,\qquad w>0.                 \tag{1}
$$
The pair can be made primitive by dividing by $\gcd(u,v)$, which also divides $w$. All solutions have polynomial bit length because completing squares gives $u^2<2c,\ v^2<2a$. The most straightforward box enumeration costs $O(\sqrt M)$ positions since $4ac=M+B^2\le4M/3$. This is still exponential in the input bit length.

## 2. A separate lattice for every sign

At each odd prime power of $M$, at least one of $a,c$ is a unit, by primitivity and the discriminant identity. That coefficient is a quadratic residue modulo the prime. This follows from the local character of a square class as in [note 259](259-paired-axes.md). Lift its two roots to the prime power and recover the other coefficient of a linear form from the cross term. Explicitly if $a$ is a unit, take $r^2=a$ and $s=B/(2r)$. Then $s^2=c$ locally. Use the reverse construction when $c$ is the unit.

Thus there are $2^{\omega(M)}$ linear forms $\ell(u,v)=ru+sv\bmod M$ with $F=\ell^2\bmod M$, independently related by sign at each prime power. Fix one and define
$$
           \Lambda_\ell=\{(u,v,w)\in\mathbb Z^3:w\equiv\ell(u,v)\pmod M\}.
$$
Its determinant is $M$, by the free coefficient of $w$ in the defining congruence. The open ellipsoid $F(u,v)+w^2<M$ has volume
$$
       \frac{4\pi M^{3/2}}{3\sqrt{ac-B^2/4}}=\frac{8\pi}3 M>8M .
$$
By [Minkowski's convex body theorem](https://math.mit.edu/~shor/lecture_notes.pdf#page=3) it contains a nonzero lattice point. One can first shrink the ellipsoid slightly and use the closed version of the theorem. At any such point $F-w^2$ is divisible by $M$ and has absolute value strictly less than $M$. It vanishes. Positive definiteness excludes $w=0$, and reversing the whole vector makes $w$ positive. Thus **every sign choice supplies a ray** satisfying (1).

This proof treats sign lattices as mathematical objects. Constructing all of them would already disclose the factorization. The visible form alone defines (1).

## 3. Why there cannot be four rays

For two solutions with $w,z>0$ in the same lattice write $x=(u,v)$, $y=(u',v')$. Use the inner product of $F$, so $2\langle x,y\rangle=2auu'+B(uv'+vu')+2cvv'$. For distinct rays put
$$
            D=2wz-2\langle x,y\rangle.
$$
Polarizing $F=\ell^2\bmod M$ shows $M\mid D$. Strict positivity follows from Cauchy–Schwarz, since equality would mean the same positive ray. Also $D\le4wz<2M$. Therefore $D=M$. It follows that
$$
                    \langle x,y\rangle=wz-M/2<0.
$$
Four directions in a plane cannot be pairwise strictly obtuse. In their circular order the four angular gaps would all exceed a right angle. This proves the upper bound of three. Here each ray is counted by its shortest nonzero vector in the lattice. A lattice-primitive vector need not be primitive in $\mathbb Z^3$.

If $M$ is squarefree, each solution of (1) lies in at least one of these lattices since square roots agree up to sign at every prime. Thus there are at most $3\cdot2^{\omega(M)}$ solutions with $\gcd(u,v)=1$ and $w>0$. At prime powers a nonunit solution need not have this sign description. For any $M$ the unit solutions still do. The existence argument does not require squarefreeness.

## 4. The exact connection to splitting

Use the two public fields of [note 259](259-paired-axes.md) and draw a single random half class $X$ as in [note 260](260-hidden-twists.md). Give the equation solver only the reduced form of $Y=X^2$, without the half or the exponents that generated it. Suppose (1) is returned. Divide to a primitive pair if needed. Since $M=kN$ with $k\le7$ and $N>7$, $w<N$. If $\gcd(w,N)>1$ it is already a proper divisor.

Otherwise the primitive pair determines a norm $w^2$ column in class $Y$. Obtain its modular root $z$ by [note 237](237-failed-roots.md) using the original $X$. A nonunit reduced leading coefficient of $X$ or $Y$ gives a proper gcd directly since those coefficients are positive and below $N$. For analysis one may always use equivalent representatives with unit leading coefficient. The singleton dependency has projected exponent one. By note 260 the conditional probability that $\gcd(z-w,N)$ is proper is $1-2^{1-\omega(N)}$ for uniform halves in a good field, or higher if the nonunit cases were already caught. Independent repeats amplify the probability. Different fields can both be tried, and every reported divisor is verifiable.

This gives a randomized polynomial-time reduction from computing the original [masses and means](196-interval-masses.md) through recursive splitting to a solver for (1) on these visible square classes. If a solver succeeds with inverse polynomial probability on the generated distribution in every good field, polynomial repetition suffices, with the mixing and generator errors controlled as in notes 259–260. Recurse on proper factors, use primality and perfect-power tests, and consolidate equal primes before taking masses. The remaining solver is a real computational requirement. The known half trivially assists in finding a solution, but using it inside the solver destroys the independence used in the probability proof.

## 5. An integer test for two answers

For two solutions, regardless of the lattice, the binary Gram determinant gives
$$
 (2wz-2\langle x,y\rangle)(2wz+2\langle x,y\rangle)
                   =M(uv'-vu')^2 .
$$
For unit values at $N$, each odd prime power of $N$ divides exactly one factor on the left, since their sum is $4wz$ and $M=kN$ with $\gcd(k,N)=1$. The gcd with $N$ of the first factor records the local sign agreement. This gives a direct comparison of integer solutions without reconstructing a class group.

## 6. Checks

[The recorded boxes](short-branches.csv) use one visible square form on each of the 1,648 fields of note 259. Full enumeration tested 633,864 nonzero pairs satisfying the strict ellipsoid bound $2F<M$ and found 13,224 primitive solutions with positive $w$. The 11,960 sign lattices were generated independently from the known prime powers for the audit.

| Lattice-primitive rays | Number of sign lattices |
|---:|---:|
| 1 | 8,354 |
| 2 | 2,866 |
| 3 | 740 |

Every pair of distinct rays in the same lattice gave exactly $D=M$. In 22 fields the lexicographically first primitive answer in $(w,u,v)$ already had a proper common divisor with $N$. In the others the modular comparison over the complete set of local linear forms had exactly the predicted fraction of uniform signs.

The theorem replaces an uncertain supply of relations by a guaranteed but sparse search. The number of valid rays is small. This does not provide an efficient way to locate a ray without knowing the corresponding linear form.
