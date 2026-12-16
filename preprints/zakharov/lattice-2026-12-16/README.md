# Why 126 vertices are impossible in dimension five

**Lean verifies 42 ≤ L(5) ≤ 125.** Here L(5) is the largest number of vertices of a hollow rational polytope in dimension at most five, with the lattice test made separately in each face. The exact maximum remains open.

[Lean statement](lean/TetraStereo/Combinatorics/LatticeBound.lean#L82) · [How to verify it](REPLAY.md) · [Download the 405-module source archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/lattice-2026-12-16/reproduction.zip)

## What changed in the formal proof?

The earlier argument allowed 126 vertices because five variables give exactly 126 monomials of degree at most four. We add **one extra lattice point**. The 127 evaluations must satisfy a linear relation. We can then show that every coefficient of that relation is zero.

The choice of the extra point matters. A point in the wrong place could introduce new zero sums throughout the configuration. The proof selects a point with a maximal set of contributing vertices, so any new zero sum is confined to that set.

This formalizes the first exclusion in the marked-face argument of [Peiwei Wu and Qian Peng, §4](https://doi.org/10.5281/zenodo.25068162). Their written argument goes further and gives 124. The contribution here is a checked proof through 125. The lower bound comes from the existing formalization of Edel’s construction. Independent mathematical review is pending.

## Follow the argument

1. **Choose coordinates.** [Normalize the lattice](lean/TetraStereo/Combinatorics/LatticePeak.lean#L16) using a basis of integral affine readings. The normalized configuration has no lattice average with positive weight at every vertex. This step matters because the original ambient lattice can contain extraneous points.

2. **Find a large support.** A support records precisely the labels used with positive weight in an integral average. The maximal supports cover all vertices. If two maximal supports had representatives of the same parity, the midpoint would be integral and its support would be their union. Thus there are at most 32 maximal supports. With 126 vertices, [some maximal support](lean/TetraStereo/Combinatorics/LatticePeak.lean#L43) contains at least three vertices. Its representative is distinct from each of them.

3. **Reduce modulo a sufficiently large prime.** The vertices have no mixed zero sum of length equal to the prime. The extra point stays distinct from the vertices of its support. The support [lies in a proper affine flat](lean/TetraStereo/Combinatorics/LatticeRank.lean#L20). Otherwise a signed correction inside the support would give a strictly positive integral average of all the labels. Deleting one coordinate preserves the zero-sum test on that flat, giving at most 36 vertices there.

4. **Protect the other vertices.** In any new zero sum using the extra point, replace that point by its original positive weights. The resulting integral average contains the entire original support. [Maximality prevents it from using any outside vertex](lean/TetraStereo/Combinatorics/LatticeInsert.lean#L17). At least 90 vertices are outside. A [polynomial contraction](lean/TetraStereo/Combinatorics/LatticeLocal.lean#L56) shows that a nonzero coefficient at even one of them would force a diagonal matrix of rank at least 90 and at most 42.

5. **Eliminate the remaining coefficients.** Multiply the relation by each coordinate difference from the extra point. This leaves cubic relations on the original vertices in the flat. Each nonzero cubic relation has no zero entries, so any two are proportional. A nonzero weight at an original vertex would [put all those vertices on a line](lean/TetraStereo/Combinatorics/LatticeFlat.lean#L39), which can hold at most two of them. The constant monomial then eliminates the last coefficient.

## Which question remains?

[The two-sided threshold](https://github.com/graviterra/mathematics/tree/335e59989b7c098feb67b9ea3fe2df6833b92ca0/preprints/zakharov/threshold-2026-12-16/) establishes that for every prime above T(106), the finite-field maximum equals L(5). The present upper bound therefore applies to those primes too. It makes no claim of 125 for every small prime. Deciding whether 43 vertices are possible would either improve the lower bound or settle the value at 42.

Graviterra · Research with ChatGPT Astra · 16 December 2026
