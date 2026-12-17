# From polynomial degree to Gaussian filtrations on arbitrarily many linear readings

**Restricted theorem.** Fix a prime $p$. Use countably many independent uniform $\mathbb F_p$ coordinates. On each finite block admit every weighted chain of partitions given by joint values of linear forms. Allow finite-support affine changes of coordinates. In characteristic $p$ there is a mass-one linear structure with filtrations satisfying (O1)–(O7) on this index system, together with (A2). The constructible closure satisfies the density requirement (A3). Over $\overline{\mathbb F}_p$ the dimensions of images of flags defined over the prime field are invariant under applying Frobenius to the matrix.

This is a written result for a fixed alphabet in matching characteristic. It is a different model from [the two-bit arithmetic construction](ARITHMETIC.md). A common rational lift, general outcome permutations and nonlinear readings are outside the conclusion. The construction combines [the existing polynomial degree filtration](LEGACY.md), [weight matching](../REPLICATION.md) and [the rank limit](../ULTRALIMIT.md).

## The input from dimension five

The Lean code defines Low by constants, sums and multiplication by coordinate functions, charging one unit of degree for each multiplication. Induction on derivations gives the upper degree bound, and forming each monomial from a constant with the available slack proves the reverse implication. Passing to successive degree quotients gives, for the space $U$ of linear readings on the block,
$$
 R(U)=\operatorname{Sym}(U)/(u^p:u\in U).
$$
Extend scalars to the chosen characteristic-$p$ field if necessary. In a coordinate basis the monomials with all exponents below $p$ form a basis, as proved in the linked note. Affine translations act trivially on the associated graded. The relation $R(U\oplus V)=R(U)\otimes R(V)$ is functorial. At $p=2$ this is exactly the exterior algebra.

## The new weights

A linear partition specifies its entire space of readable forms, since that space is the annihilator of the common kernel. Refining the partition enlarges the space. The chain therefore determines a decreasing flag in $U$. In a basis adapted to it, let $a_i$ be the last time the $i$th basis form survives. For a monomial with exponents $k_i$ give it the score
$$
 s_x(k)=\sqrt{\frac{12\log p}{p^2-1}}
       \sum_i a_i\left(k_i-\frac{p-1}{2}\right).
$$
At threshold $t$ take the span of monomials scoring at least $t$. Adapted substitutions can only raise scores in the expansion, even for negative jump times. Terms with exponents at least $p$ vanish. The inverse proves basis independence. The centering constant is unchanged since the multiset of jump times is intrinsic.

In a simultaneous splitting of two flags, the exponents of a random basis monomial are independent uniforms on $0,\ldots,p-1$. The scores have mean zero and covariance $(\log p)\sum_i a_i b_i$. For comonotone paths the two lists are simultaneously sorted. Each coordinate contributes $\log p$ entropy, so this covariance is precisely the quantile pairing. The variance is positive except for the zero path. Enlarging support pads either list with zeros using the extra forms as basis directions. Disjoint addition is tensor addition of scores. Lifting on a support adds its time increment to each $a_i$ on that support. This adds the full-information score multiplied by the increment, common to both paths being lifted. Positive scaling is immediate.

## Passing to one object

At stage $N$ use the first $N$ coordinates and take $N$ tensor copies of their algebra. Add their scores with weights $w_i=(i\sum_{j=1}^N1/j)^{-1/2}$ for $1\le i\le N$. Each fixed collection of paths and transformations is implemented at all sufficiently large stages. Earlier values are immaterial. A finite-support affine permutation acts on the reading space by precomposition with its inverse, ignoring the constant term. This acts on all copies and induces the group action on the rank limit because any fixed multiplication identity holds eventually. The weighted flags are equivariant, giving (O1).

Use a single free ultrafilter and the endomorphism construction of [the limit proof](../ULTRALIMIT.md). The weights have squared sum one and maximum tending to zero. Each fixed pair has the bivariate central limit law with the covariance above by the bounded-summand Lindeberg argument, also for singular covariance. A zero-variance coordinate is identically zero before and after passage to the limit. The rank of a pair intersection in a common splitting is the probability of meeting both thresholds. This gives (O2)–(O3), including thresholds on a deterministic coordinate. Nested steps with these marginal ranks give filtrations by continuity from the left of upper tails, the two limiting ranks and finite second moments.

Scaling, addition and lift are the exact finite identities above. The midpoint argument in the limit proof gives (O4)–(O6). Each allowed renaming of a replicated block transports its readings by an invertible linear map, and the complementary block condition ensures the unused factors are full. Reorder the tensor factors in the new block order simultaneously for every column. The [weight estimate](../REPLICATION.md) gives (O7) for every fixed matrix. Tensor separation on disjoint supports gives (A2). Pass to the metric closure of constructibles in every arity as in the limit proof. All steps survive, as do the required midpoint flags. Finally the defining monomial flags in prime-field bases are Frobenius-stable, so the image rank identity holds already at every finite stage by the minor test and hence in the limit. This last assertion includes subspaces constructed with prime-field matrices. Arbitrary extension-field constructions need not descend.
