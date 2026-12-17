# Existing ingredients and their limits

## A degree filtration from the empty-simplex problem

[EmptySimplexContraction.lean](https://github.com/graviterra/mathematics/blob/ced680f915d7ecca56cad20c0e8e52c4fd786757/preprints/zakharov/reflections-2026-12-16/lean/TetraStereo/Combinatorics/EmptySimplexContraction.lean#L22-L83) defines Low d on functions over a finite prime field and proves degree_drop. A weighted sum of translations killing monomials below degree k lowers the degree filtration by k. [MomentFive.lean](https://github.com/graviterra/mathematics/blob/ced680f915d7ecca56cad20c0e8e52c4fd786757/preprints/zakharov/reflections-2026-12-16/lean/TetraStereo/Combinatorics/MomentFive.lean#L1-L35) applies it in dimension five.

There is a direct bridge from this particular filtration to linear information flags. Write U for the vector space of linear readings on r coordinates over the field with p elements. The associated graded algebra for Low is

    Sym(U) / (uᵖ for u in U).

Indeed each polynomial function has a unique representative with each exponent less than p. Replacing tᵖ by t lowers degree and gives existence. For uniqueness use the univariate root bound in each variable successively. In the associated graded the relation becomes tᵖ = 0. The monomials with exponents below p give a basis on both sides and the presentation is invariant under linear changes of variables by the Frobenius identity. At p = 2 this is the exterior algebra.

Give U a weighted flag. In an adapted basis assign each monomial the sum of the basis grades with multiplicities. Retain monomials of grade at least a. This yields a well-defined filtration of the associated graded algebra: changing to another adapted basis replaces each generator by a combination of generators of no smaller grade, and the inverse change works the same way. A common adapted basis for a pair of flags is obtained by splitting successive intersections. Consequently a uniform monomial has independent uniform exponents from 0 through p−1. The covariance of two centered grades equals (p² − 1)/12 times the dot product of their two lists of basis grades in this splitting. Scaling by √(12 log(p)/(p² − 1)) and taking normalized sums on independent tensor copies therefore gives the Gaussian pair law by the elementary multivariate central limit theorem. For two flags on one chain this dot product times log(p) is exactly the entropy pairing, since each newly exposed independent field coordinate contributes log(p).

This algebraic argument is additional to the cited Lean lemmas. It applies to linear information in matching characteristic. Arbitrary partitions, coherence of reductions across primes and a common global arithmetic object require further results.
