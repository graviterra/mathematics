# Taking all dyadic divisions of signed relations from powered ideals

Research derivation • 15 December 2026

The first binary sign calculation and the order test can both miss a divisor present in the same data. This note gives an exact test for a third source of divisors. The source is the subgroup obtained by dividing **signed ideal relations including their seed exponents** by all possible powers of two. It is computable in polynomial time in the supplied list and its bit lengths. It does not guarantee that an arbitrary product supplies a useful list.

There is substantial precedent for factoring using prime forms, relations between squares and ambiguous classes. See [Lemmermeyer on Šimerka](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C654BEFDF97D1B2FC88623C6589ECB12/S1461157013000065a.pdf/vaclav-simerka-quadratic-forms-and-factorization.pdf), [Schnorr and Lenstra](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984c/artc.pdf) and [Lenstra and Pomerance](https://hdl.handle.net/1887/2148). The calculation below connects the sign readout in this project to the full dyadic closure of the recorded relations. [Note 223](223-dyadic-saturation.md) treated explicitly supplied principal elements. Here the input representatives may belong to nonprincipal classes and their exponents can be exponentially large in value. No claim of priority is made.

## 1. A lattice of principal relations

Use [the conventions of note 229](229-reduced-powers.md) with odd $N>3$, $M=kN\equiv3\bmod4$ and either $k=1$ or a prime as in [note 236](236-auxiliary-character.md). Let $G$ be the proper ideal class group of discriminant $-M$. For $k>1$ use the projection
$$
  \pi(H)=H T^{(1-\chi(H))/2},\qquad T=(k,k)
$$
from that note, which kills exactly $\{1,T\}$. For $k=1$ take the identity map. Every nonidentity involution in the image yields a proper divisor of $N$.

Fix a split prime ideal $I$ of norm $r$ coprime to $M$, an even positive $A$, and a list of positive integers $h_i$. For each take any primitive equivalent ideal $A_i$ of class $[I]^{A h_i}$ and norm $q_i$ coprime to $N$. Such ideals are obtained by the primitive form evaluations of [note 237](237-failed-roots.md). Nonunit values must be handled separately. At $k>1$ strip the prime ideal above $k$ from the signed list. Its class is killed by $\pi$. It occurs at most once in a primitive norm since $k$ divides $M$ exactly once.

For each split prime choose an orientation. Put $E_i$ equal to the signed prime valuation vector of $A_i$ outside $k$, and $e$ that of $I$. Let $\Phi$ send a signed vector to the product of its oriented ideal classes followed by $\pi$. Define
$$
      W_i=E_i-A h_i e,\quad W=[W_i],\qquad
      L=W\mathbb Z^n,\qquad
      L_j=\{v\in\mathbb Z^s:2^j v\in L\}.
$$
Here $n$ is the number of columns and $s$ the number of signed coordinates. Every $W_i$ is in $\ker\Phi$. The large exponent occurs in a single coordinate, stored as a binary integer. No principal generator of an ideal of norm $r^{Ah_i}$ has to be written out.

**Criterion.** A nontrivial projected two-power class is obtained by dividing these relations if and only if
$$
                   \Phi\left(\bigcup_{j\ge0} L_j\right)\ne\{1\}.
$$
At the first successful level every image has square one. A basis of that level therefore suffices to produce a proper gcd. The following details make the criterion a computable test and identify its first level.

## 2. The first division measures precisely the original sign

Working modulo two removes both orientations and the even seed contributions. At $k>1$ deleting the $k$ row leaves the kernel unchanged. Indeed each $q_i$ has Jacobi symbol $+1$ modulo $N$ because it has a modular root. When all remaining valuations are even, the exponent of $k$ is even as $(k/N)=-1$. Consequently a binary dependency is exactly a product of square norm, say $\prod_i q_i=Y^2$, with the product here and below taken over that subset.

Here is a proof that its modular sign agrees up to simultaneous reversal with the divisor carried by the half relation. Let $B_i=I^{Ah_i/2}$, so that $B_i^2=(\alpha_i) A_i$ for a field element $\alpha_i$. In the quadratic order use the reduction $\sqrt{-M}\mapsto0$ modulo $N$. It is defined since two is a unit. For fractional elements use this map locally at each prime of $N$ where they are integral. All ideals under consideration before passing to a ramified representative are units there.

Write $\operatorname{Nm}$ for ideal norm or field norm as appropriate. The root transported with the ideal is
$$
                 x_i=\operatorname{Nm}(B_i)/\alpha_i\bmod N.
$$
Its square is $q_i$ since a field element and its conjugate have the same reduction. A change of representative $B_i\mapsto(\beta)B_i$ multiplies the expression by $\bar\beta/\beta$, reducing to one. Changing the generator by a unit can only introduce an overall sign since $M>4$. For an unreduced square the formula reduces to leading root $a/g$ in note 237. For a basis change it evaluates the transported linear form at the new first vector, giving exactly the same roots up to simultaneous sign. Arbitrarily substituting independently chosen modular square roots need not satisfy this statement.

Collect prime ideal valuations. For a split prime whose two total exponents are $u,v$, we have $u+v$ even, so $u-v$ is even too. Remove a rational ideal of exponent $v$ and halve the remaining signed exponent. At $k$ an even total exponent is rational. Thus
$$
        \prod_i A_i=(d)D^2,\qquad Y=d\operatorname{Nm}(D)
$$
for $d>0$, with $D$ allowed to be fractional. Set $C=(\prod_i B_i)/D$. Then
$$
 C^2=(\gamma),\quad \gamma=d\prod_i\alpha_i,\qquad
 \frac{\prod_i x_i}{Y}=\frac{\operatorname{Nm}(C)}{\gamma}\pmod N.
$$
The inverse class of $C$ after projection is exactly $\Phi(\sum_i W_i/2)$.

For completeness any involution has a representative $P_v=(v,(v+\sqrt{-M})/2)$ where $v$ is an exact divisor of $M$, meaning $\gcd(v,M/v)=1$. This follows from the boundaries $B=a$ and $a=c$ of a reduced ambiguous form. On the second boundary change the first vector to $(1,-1)$, obtaining $v=2a-B$. Primitivity gives coprimality in both cases. The principal class uses $v=1$. Locally $P_v$ has generator $\sqrt{-M}$ at primes dividing $v$ and generator one elsewhere. Indeed $v$ is a local unit times $M$ at the former primes. Thus $P_v^2=(v)$.

Write $C=(\beta)P_v$. Up to sign the displayed ratio becomes $\bar\beta/\beta$. At primes of $N$ away from $v$, $\beta$ is a local unit and this gives $+1$. At primes of $N$ dividing $v$, $\beta\sqrt{-M}$ is a local unit, so conjugating gives the extra sign $-1$. These equalities hold modulo the whole prime powers because the reduction kills $\sqrt{-M}$ there. Uniform signs correspond exactly to the principal class or the auxiliary class $T$ before projection. This proves the claimed first-level equivalence, including inputs with repeated prime factors.

## 3. Complete division in polynomial time

Use column Hermite form to get a $\mathbb Z$-basis $V$ of $L$. At one stage find a binary kernel basis of the current columns with distinct dependent indices. For each dependent column replace it simultaneously by half the sum in its binary dependency, keeping all independent columns fixed. The new columns are integral. They generate the next level because any even combination reduces modulo two to a sum of these binary dependencies, and the discarded even coefficients give old columns after division. The old lattice remains included since each replaced column is twice its replacement minus retained columns. Independence over the rationals is preserved.

After each step evaluate the new columns by binary powering and reduced composition. At the first nontrivial image use [the ambiguous boundary calculation](236-auxiliary-character.md). If the binary kernel becomes zero, no further enlargement is possible. A step with kernel dimension $d$ reduces every fixed nonzero maximal minor in absolute value by $2^d$. Thus the number of rounds is bounded by the bit length of any initial nonzero maximal minor. The rank-zero case is already finished. Hadamard bounds this length by a polynomial in the list size. Each round increases the largest coefficient by at most a factor of the rank or one, whichever is larger. The Hermite basis can be computed in polynomial bit complexity, as used in [note 223](223-dyadic-saturation.md).

In particular **equal rational and binary ranks preclude any gain at any depth**. Indeed integer basis change from a generating list to a lattice basis preserves its span both modulo two and over the rationals. A rank gap permits an enlargement. It alone need not force an arithmetic split.

## 4. No factorization of the supplied norms is required

Include the seed among the norms during oriented gcd refinement in note 229. On each final coprime base repeatedly take the exact integer square root while it is a square, doubling its signed row at every step. Keep the orientation given by the middle coefficient, reduced at the smaller base. Disjointness is preserved. Every remaining base has some prime with odd valuation. Hence the expansion from these coordinates to signed prime valuations is injective modulo $2^j$ for **every** $j$, by selecting that odd coordinate in each disjoint support. In particular the same integral combinations can be divided at every level. Evaluate each base by its ideal with the retained middle coefficient. The compressed procedure produces the same images as full prime factorization. A row of zero contributions may be discarded.

This is a list-dependent polynomial procedure. None of the bounds give a polynomial number of useful input rows on every $N$.
