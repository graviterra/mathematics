# A pair of complementary bases for every square root class

Research derivation and finite checks • 15 December 2026

Fix the single known root $D=(a,b,c)$ of [note 266](266-branch-coordinates.md). It determines integral matrix equations having exactly **one normalized solution for every unitary divisor** $d$ of $M$, meaning $d\mid M$ and $\gcd(d,M/d)=1$. Complementary divisors have the same reduced output form. Their bases, and their signs, differ by an explicit quarter turn and rescaling. This also explains how to sum over these divisors when the individual signs have been forgotten.

## 1. A canonical basis

Put
$$
 H=\begin{pmatrix}2a&b\\b&2c\end{pmatrix},\quad
 J=\begin{pmatrix}-b&-2c\\2a&b\end{pmatrix},\quad
 \Gamma_d=\{v\in\mathbb Z^2:Hv=0\bmod d\}.
$$
The gcd of the entries of $H$ is one and $\det H=M$, so the Smith invariants are $1,M$. Hence $[\mathbb Z^2:\Gamma_d]=d$ for $d\mid M$.

Take an integer matrix $S$ and compute $d=\det S$. Require all the following tests.

* $d$ is a positive unitary divisor of $M$, and $HS=0\bmod d$.
* $D\circ S/d$ is an integral primitive reduced form in the convention of [note 229](229-reduced-powers.md).
* The first nonzero entry read down the columns of $S$ is positive.

**Claim.** For each such $d$ there is exactly one matrix $S_d$ passing the tests. Its output $D_d=D\circ S_d/d$ has class $[D]P_d$, where $P_d$ is the ambiguous class of [note 252](252-powered-saturation.md).

The first test already makes the columns a basis of $\Gamma_d$ by equality of indices. To prove existence, make a proper change of variables so that $a$ is prime to $d$. One can use first vector $(1,l)$ where $l$ is the largest divisor of $d$ coprime to the original $a$, obtained by gcd saturation. At primes dividing $a$ and $d$, the new leading value is $cl^2$ modulo the prime, a unit. At the other primes of $d$ it is $a$ modulo the prime.

In these temporary coordinates choose $h=-b/(2a)\bmod d$. The columns $(d,0),(h,1)$ are a basis, giving
$$
             (ad,\ b+2ah,\ D(h,1)/d).
$$
The last entry is integral by $4aD(h,1)=(2ah+b)^2+M$. It is a unit at each prime of $d$ since $M/d$ is a unit there. Away from $d$ the transformation preserves primitivity. The discriminant is $-M$. The middle coefficient is $b\bmod 2a$ and $d\bmod 2d$, which is the coprime composition with $(d,d)$ by note 229. Reduce the form, tracking the basis. Uniqueness follows since two oriented bases differ by a proper integral change, each proper class has one reduced representative, and its proper automorphisms for $M>3$ are $\pm I$. For the last assertion an orientation preserving isometry of a plane lattice is a rotation, whose integral trace if different from $\pm2$ is $0,\pm1$. A nontrivial rotation of this kind would put a unit of order four or six in the quadratic order. Those units require discriminant $-4$ or $-3$ respectively.

The entries have polynomial bit length. Completing squares gives $M y^2\le4aD(x,y)$ and $M x^2\le4cD(x,y)$. On both columns $D(x,y)\le dM$ since every outer coefficient of a reduced form here is at most $M$. The basis construction and reduction are polynomial once $d$ is supplied.

## 2. Complement and local signs

Write $\operatorname{can}$ for the simultaneous sign normalization. Then
$$
           \boxed{ S_{M/d}=\operatorname{can}(JS_d/d),\qquad D_{M/d}=D_d. }
$$
Indeed $J^2=-MI$, $\det J=M$ and $D(Jv)=MD(v)$. The candidate matrix is integral by the first test, its determinant is $M/d$, and applying $J$ again shows the other divisibility condition since the rows of $J$ are the rows of $H$ up to a signed permutation. Its reduced form is unchanged. Uniqueness gives the result.

For a matrix $S$ write $S^{(2)}$ for the action on $(x^2,xy,y^2)^t$ induced by $S$ on $(x,y)^t$. The matrix
$$
                        V_d=U_D S_d^{(2)}/d
$$
is integral. Each column of $S_d$ lies in the derivative kernel modulo $d$, on which all three quadratic coordinates of $U_D$ vanish by [note 267](267-content-law.md). That calculation applies also to nonprimitive pairs by substitution on the kernel line at each prime power. Use the sum of the two columns to get the mixed term. The determinant of $V_d$ is $M$ and it preserves the same identity as $U_D$ since the symmetric determinant scales by $d^2$. Its bottom row is $D_d$.

Here is a direct verification of its sign. At every prime power outside $d$ one can divide by $d$ without changing the sign equation. For a prime power $p^e\mid d$ complete a square using a unit $a$, or interchange the two variables for a unit $c$. In the first case the original unreduced linear sign is $(A,(b-2Ah)/(2A))$ locally, with $A,h$ as in note 266. It is the correct one by substitution into the columns of $U_0$. More generally the integer row $w+\ell(u,v)$ on the quadratic parametrization, using a lift of $\ell$, vanishes modulo $p^{2e}$ on the derivative kernel modulo $p^e$. To see this independently of the unit pivot, lift the sign on the **top two rows** so that it agrees with the bottom row on the two monomial columns whose minor is a unit modulo $p$. Substituting a kernel pair into any two such lifts changes the result by a multiple of $p^{2e}$. In the $a$-unit case this lifted row on the first two columns gives
$$
             w+\ell(u,v)=(2ax+by)^2/(2a).
$$
In the $c$-unit case the lift on the last two columns gives $(bx+2cy)^2/(2c)$. Indeed the two top rows annihilate $(2c,-b,2a)^t$ while the bottom row gives $M$. The row $w-\ell$ therefore has just one nonzero entry, either $M/(2a)$ in the last position or $M/(2c)$ in the first. Subtract it from $2w$. All denominators here are local units. Reduction of the top rows merely transports the lift. Dividing by $d$ now proves the **opposite** sign modulo $p^e$. The same argument on the sum of the columns proves the sign equation on the mixed column.

Thus the image of $V_d$ is contained in the sign lattice obtained by reversing exactly the components at $d$. The two indices are $M$, so they agree. Since $D_d$ has the same class square as $D$, the argument of note 266 comparing integral isometries gives $V_d=U_{D_d}$ up to simultaneous sign on the top rows. In detail the sign lattice comes from some reduced root by section 2 of that note. The transition identifies its height form properly with $D_d$, so it is $D_d$. Its proper stabilizer is $\{\pm I\}$ and both act trivially on the symmetric square.

## 3. What can be averaged

Every expression unchanged by interchanging $d$ and $M/d$ can therefore be summed over the reduced root classes with no orientation decision. For example each class contributes the single integer
$$
          (\det S_d)^j+\big(\det(JS_d/d)\big)^j=d^j+(M/d)^j
$$
to the sum of $j$th powers of unitary divisors. One can even recover the two determinants given the corresponding reduced root **without being given a change of basis**. Compute both sign rows from note 266 and take the gcd of $M$ with both coordinates of their sum. At every prime at least one row coordinate is a unit, so this gives exactly one of $d,M/d$. The other follows by division. This explanation still requires reaching the other root classes. Counting solutions of a polynomial-size test has no established polynomial evaluation cost here.

## 4. Checks

[The basis table](complement-bases.csv) verified all 11,960 normalized matrices on the 1,648 forms from note 264. Exactly 5,980 had the reversed top rows relative to the reduced root convention. In 1,256 cases the first column had nontrivial ambient content. Every complement agreed entry for entry after normalization, including the cases with repeated prime powers. The experiment used known prime powers to list $d$.
