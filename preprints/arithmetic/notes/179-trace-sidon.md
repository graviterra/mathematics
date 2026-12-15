# A trace equation cuts a cyclic orbit down to a Sidon set

Research derivation • 14 December 2026

**Proposed theorem.** There is a deterministic algorithm taking a composite integer $N$ alone, returning a verified proper divisor in time polynomial in its bit length $b$ whenever at least one prime divisor $p$ satisfies
$$
                  4p-1=D y^2,\qquad D\in\{11,19,43,67,163\} .       \tag{1}
$$
The other factors are unrestricted. This is a proper split guarantee. If all prime factors satisfy the promise, primality testing and recursion give complete factorization. These statements concern a proof on paper, with component tests below. There is no assertion of practical efficiency, a full implementation or historical priority.

The new step in this research record is to use the local test of [note 178](178-infinitesimal-test.md) as a way to read **which cyclic subgroup contains Frobenius**. The subgroup has up to $r-1$ elements at an auxiliary prime $r$. Its intersection with the trace equation has order at most about $\sqrt r$. This turns an orientation ambiguity into a polynomial reconstruction even when there is no preferred generator. The arithmetic collaborator identified the Sidon argument, the ordered-line count and the auxiliary prime 41. The argument below includes the component accounting needed to use them without a factorization.

The promise comes from [Cheng's randomized $4p-1$ method](https://eprint.iacr.org/2002/109.pdf). [Sedláček et al.](https://crocs.fi.muni.cz/_media/publications/pdf/2019-secrypt-sedlacek.pdf) give a simplified method and probability analysis. The distinction here is a worst-case deterministic construction over the stated subfamilies, including the case when ordinary division polynomial tests vanish at every prime. No general inference from a small failure probability is used.

## 1. A curve and a nonsquare on a hidden component

Try the five rows of the table. Put $j=-J^3$, and take $A=3j(1728-j)$, $B=2j(1728-j)^2$ in note 178. This curve has invariant $j$.

| $D$ | $J$ | $r_0$ | $-D\bmod r_0$ |
|---:|---:|---:|---:|
| 11 | 32 | 5 | 4 |
| 19 | 96 | 5 | 1 |
| 43 | 960 | 17 | 8 |
| 67 | 5280 | 17 | 1 |
| 163 | 640320 | 41 | 1 |

The invariants are the class number one values in [Booher, Table 1](https://www.math.canterbury.ac.nz/~j.booher/expos/class_number_one.pdf#page=16). The norm equation and [Sutherland, Corollary 21.11 and following construction](https://math.mit.edu/classes/18.783/2023/LectureNotes21.pdf#page=8) give $a_p=\pm1$ on the correct run. The two possible twists exchange the signs. Fixed exceptional primes and primes dividing the model constants are handled by trial division or gcd. No square root of $-D$ modulo $N$ is needed.

On $E[r_0]$ Frobenius has characteristic polynomial $T^2-a_pT+p$ and discriminant $-Dy^2$, a square modulo $r_0$. Its eigenvalues are nonzero. At least one eigenvalue $c$ has even multiplicative order $h$. For 5 and 17 the only odd-order unit is 1. For 41 the odd-order units are $1,10,16,18,37$, and no two with repetition sum to $1$ or $-1$. These facts also work with a repeated eigenvalue. Try every even-order $c$.

Use the finite étale algebra of nonzero $r_0$-torsion points over $\mathbb Z/N$. For every member $u$ of a basis form
$$
 \lambda=\sum_{j=0}^{h-1}(-1)^j u\circ[c]^j,\qquad
 t_0=\lambda^2 .
$$
Here $[c]$ denotes scalar multiplication. Then $\lambda\circ[c]=-\lambda$. The square lies in the subalgebra $C$ of functions invariant under $[c]$. At a nonzero eigenpoint $P$ for the correct $c$, its orbit consists of $h$ distinct points, and Frobenius acts there by $[c]$. This orbit is a rational geometric point of the quotient represented by $C$. Some basis function gives $\lambda(P)\ne0$, since after base change the values of functions on distinct points can be assigned independently. Then $\lambda(P)^p=-\lambda(P)$, so $t_0(P)$ is a nonsquare in $\mathbb F_p$. In particular its square root is outside that field.

Keep calculations over $C$ with $t_0$ invertible, trying each basis function in a separate run. At least one run has a rational component with a nonsquare at the desired $p$. Only this component is needed. Its identity is never requested from an oracle. Keep the same $C,c,u$ through the reconstruction. A repeated $p$ already yields a split by the singleton test in note 178. Henceforth $p\parallel N$.

## 2. How to test a subgroup without a chosen eigenbasis

Take $r>3$ prime coprime to $N$ with $-D$ a nonzero square modulo $r$. All ranks in this section are over the current coefficient component of $C$, so they count geometric objects on that component. Write $G=(\mathbb F_r^\times)^2$. Enumerate its cyclic subgroups $H$ by enumerating generating pairs and deduplicating.

Consider the set of ordered pairs $(L_1,L_2)$ of distinct lines in $E[r]$. It has $r(r+1)$ elements. Above a pair consider all ordered bases $(P_1,P_2)$ with $P_i\in L_i\setminus\{0\}$. Scaling the two columns gives a simply transitive action of $G$. For a chosen $H$, the **labels** are the $H$-orbits of these bases. There are $n=(r-1)^2/|H|$ labels per line pair.

Apply note 178, section 4 to these labels fiber by fiber, taking the union of the passing trials over $c,k$ in that test. Its trial parameter $c$ is unrelated to the fixed eigenvalue in section 1. Let $R_H$ be the number of passing ordered line pairs, a rank over $C$. At a rational line pair with ordered Frobenius eigenvalues $(a,b')$, Frobenius on the labels translates by $(a,b')H$ on $G/H$. Thus all labels are fixed if $(a,b')\in H$ and none are fixed otherwise. The result there is exact.

The same test at a moving pair need not have a rationality interpretation. Its passing set is still Frobenius invariant, by construction over the base algebra. This distinction is essential for the next count.

If Frobenius has a repeated eigenvalue, its discriminant gives $p=1/4\bmod r$. Always include that residue. Otherwise write $a,b'$ for the two distinct eigenvalues and $d$ for the order of $a/b'$. Then $d\mid r-1$ and $d>2$, since $a=-b'$ would give trace zero. Exactly two ordered pairs are fixed. In a basis of eigenvectors every remaining projective line moves in an orbit of length exactly $d$, by multiplication of its nonzero slope by the ratio. Every other ordered pair therefore has orbit length $d$ as well. It follows that
$$
             R_H\equiv {\bf1}_{(a,b')\in H}
                          +{\bf1}_{(b',a)\in H}\pmod d .             \tag{2}
$$
This congruence discards all uncalibrated answers. It also explains why choosing a single arbitrary eigenbasis without a descent argument would leave a gap.

Try every divisor $d>2$ of $r-1$. For this guess declare positive the cyclic subgroups with $R_H\bmod d$ equal to 1 or 2. Retain their inclusion-minimal members. If there are more than two, discard the guess. For the true $d$ the retained subgroups are precisely those generated by $(a,b')$ and $(b',a)$, possibly equal. Indeed each is positive, each positive subgroup contains one of them, and their orders are equal. There is no cumulative guessing of a divisor across primes.

## 3. The Sidon bound

For each retained cyclic group use $H^+=\langle H,(-1,-1)\rangle$, of size at most $2(r-1)$. This absorbs the unknown sign of the trace without changing a product. Put
$$
       S=\{(u,v)\in H^+:u+v=1\}.
$$
The ordered ratios of distinct members of $S$ are all different. For a prescribed ratio $(g_1,g_2)\ne(1,1)$ the lower member satisfies $u+v=1$ and $g_1u+g_2v=1$. These have at most one common solution, including the parallel case. Hence
$$
           |S|(|S|-1)\le |H^+|-1\le 2r-3 .
$$
This is the elementary multiplicative Sidon property used here. Collect the residues $uv$ from every such intersection, together with $1/4$. Since the determinant of Frobenius is $p\bmod r$, the resulting list $S_r$ contains $p\bmod r$ on the correct component. Its size is at most
$$
        1+2\tau(r-1)(1+\sqrt{2r})=O_\epsilon(r^{1/2+\epsilon}) .     \tag{3}
$$
The divisor estimate follows by bounding $e+1\le2^e\le\ell^{\epsilon e}$ for all sufficiently large primes $\ell$, absorbing the bounded suprema for the finitely many others. Even wildly wrong answers for the other guesses cannot violate the size bound. This is a statement about counting the possible residues of a single hidden factor. The norm of a product of exactly two local factors plays no role.

## 4. Polynomial reconstruction

Use all these split primes in $[b^4/2,b^4]$ for sufficiently large $b$. The [prime number theorem in fixed arithmetic progressions](https://math.mit.edu/classes/18.785/2025/lectures.html) gives total log weight $\gg_D b^4$ there, even just for the class $1\bmod 4D$. With $\epsilon=1/8$ in (3) this gives
$$
                      \sum_r\frac{\log r}{|S_r|}\gg_D b^{3/2}.
$$
For an effective stopping rule, increase a dyadic upper bound $R$ until the split primes through it give $\sum_r \lfloor\log_2 r\rfloor / [1+2\tau(r-1)(1+\lceil\sqrt{2r}\rceil)]>2b$. This uses only the known upper bounds and $D$. The same argument proves $R=O_D((b+1)^4)$. Trial divide through $20(R+42)^6$ first, which covers the auxiliary primes and the projection bounds in note 178 since $n\le(r-1)^2$. This deliberately loose trial limit is for the complexity proof. Any success yields a proper divisor immediately.

The [mixed residue theorem](30-mixed-residues.md) now applies to the integer $p$ in $[1,N]$ with monic tests $\prod_{s\in S_r}(X-s)\bmod r$. Alternatively [note 104](104-residue-trees.md) with one-digit leaves has $R_r=r/((r-1)|S_r|)$ in its notation. Try every dyadic size interval and verify the proposed divisors. The score exceeds even $\log N$ and no guess of the local orientation is made jointly across primes.

## 5. Circuit size and descent over the input ring

The following details specify how to carry out the rank calculation. They rule out an implicit field-splitting step.

1. With $r$ invertible, $E[r]\setminus0$ is represented by the affine equations $y^2=f(x),\ \psi_r(x)=0$. The leading coefficient of $\psi_r$ is $r$, and the rank is $r^2-1$. Over each good residue field the geometric points are distinct since multiplication by $r$ is étale. Scalar actions by nonzero residues can be evaluated by division polynomials with invertible denominators on this algebra. These facts follow from the standard elliptic torsion theorem and [the multiplication formulas](https://arxiv.org/pdf/1303.4327). In the square of this algebra discard the loci $P_2=[i]P_1$ for $1\le i<r$ using idempotents. The remainder represents ordered bases, rank $(r^2-1)(r^2-r)$.
2. Invariants for $G$ represent ordered line pairs, those for $H$ represent labels, with the inclusion giving the projection. They can be computed as simultaneous kernels of action differences. On geometric points the invariant functions are exactly those constant on each orbit. All small group orders are units after trial division, so averaging is also available. The same procedure works for $C$ in section 1.
3. Use [note 178, section 5](178-infinitesimal-test.md) for bases, partitions, tensor products, rank and projection of passing loci. On a rational pair the chosen basis evaluates over $\mathbb F_p$ as required for the trial proof. On moving pairs every partition or choice made by ring operations is equivariant for Frobenius. For example a basis of a module over the line-pair algebra can be selected by pivoting among its ambient generators on idempotent pieces. The pieces can be processed separately and then reunited. The rank in (2) is always that of the entire passing subset over the coefficient base, never the rank on one isolated moving pair.
4. Over $C$, differing values of the integer rank $R_H$ are separated by idempotents. Retain and refine these pieces throughout all $H,r$. The number of disjoint nonzero pieces is bounded by the rank of $C$, a constant. If a pivot over $\mathbb Z/N$ instead supplies a divisor the algorithm has already succeeded. Otherwise one final piece contains the promised rational component. Run reconstruction on each piece using its lists. There is no exponential choice of components.
5. There are polynomially many subgroups, trials and ring operations on polynomial rank algebras. Forming the pairwise comparison algebra multiplies two polynomial ranks. The number of nested products is fixed. All coefficients are reduced modulo $N$ or occur in the polynomial-size integer reconstruction of the cited notes. The algorithm may discard inconsistent runs and return failure when the promise is absent. A verified divisor is sound on any input.

## 6. Scope and further consequence

The same proof works from a public curve with trace $\pm1$ at an unknown simple prime, a polynomial-rank auxiliary base with a rational component carrying a nonsquare, and enough split characteristic polynomials known at small $r$. If the split primes are known only as a subset promise, the lists at other primes may be incorrect. One must use the error-tolerant agreement bound and account for the cost of the incorrect tests. No such use is needed in (1).

This explicitly avoids a limitation of the [shared exponent model](170-orientation-moments.md). The determinant gives the ordinary multiplicative character. The trace supplies a second relation on the very same orbit. It cannot be recovered by simply changing coordinates on a list of determinant guesses. The family (1) is sparse. The proof does not supply an appropriate curve for an arbitrary prime factor, handle every discriminant of Cheng's method, or reduce the growing exponent in the original progression problem without another promise. In particular no claim is made here for $D=3$, where the chosen model and the nonzero derivative hypothesis break down.

## 7. Computation and what it establishes

The [local table](tangent-lifts.csv) uses six examples of (1) per discriminant. PARI checked the invariant and the two possible traces. Over each of the 30 extension fields an actual nonzero auxiliary torsion point with the desired eigenvalue was constructed. At least one alternating sum produced a nonsquare at each field, including the $41$-torsion cases. On the same 30 base fields, 1,680 division polynomial evaluations check the paired construction and its lifts, including 1,260 using a repeated prime. These finite examples are well below the conservative trial cutoffs. They exercise the mathematics with those cutoffs bypassed.

The [orbit tests](trace-orbits.csv) enumerate 1,732 cyclic subgroups across 16 auxiliary primes. They check the Sidon bound on every enlarged subgroup, 12 repeated eigenvalue cases and 204 distinct-eigenvalue cases. Three different assignments of answers to whole moving orbits were used in each distinct case. The decoder was given the ranks, without the true projective order. The correct residue survived all 612 decodings. The largest returned list in these trials had five elements.

These are component tests. The arithmetic tests use known local fields. The orbit tests simulate the answers at fixed fibers from their group action and supply independent invariant answers elsewhere. They do not construct the full global finite étale algebra, test all the idempotent refinements over an unknown composite or benchmark the large lattice. The [replay instructions](REPLAY.md) distinguish these checks from the direct composite-modulus examples of note 178.

Some prior explorations considered whether a point killed in a quadratic extension at a second prime $q$ forced a short interval around a multiple of $p$. The derivative and label-collision argument removes the need for a bound on $q$ or a classification of its group order. An earlier two-factor idea used the norm of the product of two Frobenius elements. The Sidon bound works one prime at a time and avoids that restriction. The separate [interpolation](180-three-poles.md) and [rank](181-correlated-ranks.md) bounds explain the limitations of trying to solve the problem with the previous measurements alone.
