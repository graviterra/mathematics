# Rigidity of the congruence lattice in the volume argument

Research derivation and finite checks • 15 December 2026

[Note 264](264-short-branches.md) proves by volume that a bounded integer solution exists. Could one choose a completely different modulus and obtain a lattice for that argument without choosing a local square root? There is an exact constraint on this approach. The proof is elementary and concerns this specific sufficient volume test.

Let $Q(u,v,w)=F(u,v)-w^2$ and $P(u,v,w)=F(u,v)+w^2$ for the same form $F$ of discriminant $-M$. Take any nonsingular integer matrix $U$ of size three, lattice $L=U\mathbb Z^3$, index $I=|\det U|$ and any positive integer $q$. Assume
$$
     Q(L)\subset q\mathbb Z,\qquad
     \operatorname{vol}\{P<q\}>8 I .                                  \tag{1}
$$

**Theorem.** These assumptions force $M I^2=q^3$. If $M$ is odd and squarefree, they force $q=M d^2$ and $I=M d^3$ for an integer $d\ge1$. From any such $U$ one can recover a linear form $\ell$ with $F=\ell^2\bmod M$ in polynomial time without factoring $M$. Conversely such an $\ell$ gives a lattice satisfying (1) with $q=M$.

## 1. A determinant with no rounding freedom

Let $A$ be the integral polar matrix of $Q$, with diagonal $2a,2c,-2$ and off-diagonal $B$ in the first two coordinates. Then $\det A=-2M$. The matrix $U^\mathsf{T} A U/q$ is integral by polarization and has even diagonal. In odd dimension such a matrix has even determinant, because modulo two it is alternating. Therefore $M I^2/q^3$ is a positive integer. The volume in (1) is $8\pi q^{3/2}/(3\sqrt M)$, so
$$
                      1\le M I^2/q^3<\pi^2/9<2.
$$
It is exactly one. Taking prime valuations gives the claimed $q,I$ in the squarefree case. The determinant argument itself allows repeated prime factors.

## 2. Extracting the sign even if every column has content

Let $c_0$ be the gcd of the nine entries of $U$. Replace $U$ by $U'=U/c_0$. Then $c_0^3\mid I=M d^3$, so $c_0\mid d$ by squarefreeness. Set $d'=d/c_0$ and $q'=M(d')^2$. The new lattice satisfies $Q(U'\mathbb Z^3)\subset q'\mathbb Z$.

Fix $p\mid M$. Modulo $p$, $Q$ factors as the product of two distinct linear forms with planes $w=\pm\ell_p(u,v)$, using [note 264](264-short-branches.md). A vector space contained in the union of two proper planes is contained in one of them. Otherwise adding vectors in opposite planes outside their intersection gives a contradiction. The image of $U'$ is nonzero modulo $p$ by the content removal.

It cannot lie entirely in the intersection of the two planes.

* If $p\nmid d'$, the determinant of $U'$ has valuation one, so its reduction has rank two.
* If $p\mid d'$, the values of $Q$ on the lattice are all divisible by $p^2$. A vector nonzero in the intersection modulo $p$ has $w=0\bmod p$ and its first two coordinates are in the radical of the reduced form. If $a$ is a unit modulo $p$, then $2au+Bv=0\bmod p$ and $v$ is a unit. The identity
$$
             4aQ=(2au+Bv)^2+Mv^2-4aw^2
$$
gives valuation exactly one, a contradiction. If $a$ is a nonunit then $c$ is a unit and the swapped identity works.

Thus some last coordinate is nonzero modulo each prime of $M$. The gcd of the three last coordinates with $M$ is one. Use Bézout coefficients to combine columns to get $(u,v,w)$ with $w=1\bmod M$. Polarizing the local square identity at this vector recovers
$$
             r=(2au+Bv)/2,\qquad s=(Bu+2cv)/2\pmod M .
$$
In fact on the selected plane the polar row of $F$ is $2w(r,s)$ modulo $p$. The equations hold simultaneously by CRT, with a unique orientation modulo every prime. Verify $r^2=a$, $2rs=B$ and $s^2=c$ modulo $M$. All operations are integer gcds and modular arithmetic. Conversely the kernel of $w-ru-sv\bmod M$ gives exactly the lattice from note 264.

In particular $q=M$ gives precisely the lattices of note 264 in the squarefree case. After content removal the lattice is contained in the selected sign lattice, and for index $M$ containment is equality.

## 3. Testing changed moduli

[The reflection tests](lattice-rigidity.csv) cover the 1,582 squarefree fields from [the solution boxes](short-branches.csv). Start with one known sign lattice. For an integer vector $v$ and $D=Q(v)\ne0$ use
$$
                 R_v(x)=D x-(v^\mathsf{T} A x)v .
$$
Expansion gives $Q(R_v x)=D^2Q(x)$ and $|\det R_v|=|D|^3$ by its action on the line of $v$ and its orthogonal complement. The resulting lattice satisfies (1) with $q=M D^2$. The test vectors were constructed using known local roots to exercise all orientations. The extraction procedure itself was given only the transformed basis and form.

All 11,504 transformed bases passed the determinant and square-root checks. In 9,922 of them the common content was greater than one. Even after removal, in 1,989 cases $d'$ was divisible by every prime of $M$, so merely looking for an invertible determinant after division by the obvious common content would not suffice.

## Limit of the result

The construction in note 264 and the extraction here concern *some* sign choice. A lattice derived from the very same hidden half that will be used for the final comparison can give a uniform sign. This theorem does not rule out a way to compute a suitable lattice using only the visible form, a different convex body, a nonlattice argument, or an algorithm exploiting a nonunit right away. It identifies exactly what a different modulus with the same divisibility and ellipsoid volume guarantees would have to supply.
