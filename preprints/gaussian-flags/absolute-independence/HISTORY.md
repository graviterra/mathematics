# Two continuations of exactly the same observed geometry

**Theorem for the seven positive linear readings.** There are two rational Gaussian filtration systems with identical median subspaces, identical joint distributions for every pair at every pair of thresholds, the binary relabelling action, and independence of every line construction from every construction on an outside point. At the upper quartile the three-way spreads differ by exactly **45/1024**. Neither construction is assumed to give a common sum flag on a line.

## Reversing the construction

Start with the integral blocks in [the repair](REPAIR.md). Drop the requirement to include equal numbers of primal and dual copies. Let $a,b$ count primal copies per deletion with the deleted point zero and full respectively. Let $a',b'$ count dual copies indexed by the same choices before annihilation. Add $c$ empty and $c'$ full scalar copies overall.

Recounting the decompositions there gives the table below. Singleton and pair counts are per labelled pattern, and one triangle counts for two dimensions.

| Type | Total | In outside point |
|---|---:|---:|
| Empty | $c+7a+4b$ | $6a+4b$ |
| Singleton | $2a+b+2b'$ | $b+2b'$ |
| Pair | $2a'+b'+2b$ | $2a'$ |
| Full | $c'+7a'+4b'$ | $c'+a'$ |
| Triangle | $4(a+b+a'+b')$ | $b+4a'+3b'$ |

Demand exact halving of the multiplicities. The singleton and pair rows force $b+2b'=2a$ and $b'+2b=2a'$, so both marked counts are even. The two scalar endpoints then determine $c,c'$. All solutions in nonnegative integers are
$$
 (a,b,c)=(m+2n,2m,13m+10n),\qquad
 (a',b',c')=(2m+n,2n,10m+13n).
$$
The triangle equation holds automatically. The dimension is $128(m+n)$. This classifies the copy counts **within this block family under the indicated halving conditions**. It does not give a minimum dimension for arbitrary models.

For $(m,n)=(1,0)$ the type counts are $(28,4,8,24,20)$. Each reading has dimension 64, each pair meets in 32, each line meets in 24 and its sum has dimension 100. The outside step contains 12 of those 24 and 50 of those 100. The two excesses are both exactly zero. Reversal swaps $m,n$ and the two defects $1/16,1/32$ without changing their sum $3/32$. The self-dual choice $(1,1)$ gives the 256-dimensional model.

## Continuous filtration with just one finite block per fibre

For each of the seven readings draw an independent magnitude $R_i$ with the law of the absolute value of a centred normal of variance $\log 2$. Give its subspace $U_i$ score $R_i$ and the quotient score $-R_i$. At threshold $t$ the step is the whole space for $t\le -R_i$, the given $U_i$ for $-R_i<t\le R_i$, or zero otherwise. Use measurable fields of rational subspaces modulo null sets, with expected dimension divided by the block dimension. Limits and the dimension axioms follow by finite-dimensional fibre stabilization, as in [the earlier two-bit model](previous/TWO_BITS.md). Relabelling permutes the magnitudes as well as the integral blocks.

Any two distinct median spaces split simultaneously with four equal dimension fractions. Their scores on a uniform basis index thus have independent fair signs, independent of the two magnitudes. This proves the entire pair law. For a line and outside point the halving table splits the ambient space as $H\otimes\mathbb Q^2$ with the three line subspaces acting on $H$ and the outside subspace on the second factor. This works for all thresholds at once. Line constructions use only the three line magnitudes, and the outside use only its independent magnitude. Images, preimages, sums and intersections retain the factor separation. The row and column intersection defining the box product of two such spaces is their tensor product by choosing complements in the two factors. Its normalized dimension therefore multiplies before integration, and independence of the magnitudes makes it multiply after integration. This proves the entire matrix assertion for these generators. The construction works with either 128-dimensional block or their sum.

In particular, this continuous lift uses ordinary measurable fields without a limit of growing tensor powers. For a tail probability $q$, a given reading is in its nontrivial step with probability $2\min(q,1-q)$. For a line, the only non-distributive component of the median triple is its fraction $5/32$ of triangles counted with multiplicity divided by ambient dimension. A triangle contributes a unit failure of distributivity only when all three steps are nontrivial. By the dimension identity for three subspaces the gain at that threshold is
$$
 q(1-q)-\frac5{32}\,[2\min(q,1-q)]^3.
$$
Indeed the defect of distributivity is the dimension of $U_1\cap(U_2+U_3)$ minus that of $(U_1\cap U_2)+(U_1\cap U_3)$. Expanding by modularity gives $q(1-q)-(\alpha+\beta)$ for pairwise independent readings.

## Same first step, different continuation

Use the self-dual block in both systems. For the second system, use the nested binary-digit construction at the end of [the repair note](REPAIR.md), implemented in the [rank limit](ULTRALIMIT.md). A Gaussian upper quartile step means the top quarter of grades, so it imposes the event that the first two digits are both one. There are no threshold atoms in the limit.

The two systems can live on the **same** distinguished linear structure. At stage $k$ take $k$ copies of the block for the digits, and one extra scalar coordinate space with basis indexed by seven independent uniform $k$-bit strings. The first system uses only the first block, taking the seven magnitudes from half-normal quantiles at the midpoints of the seven discrete uniform grids on that extra factor. The second uses all block digits and ignores the extra factor. The median spaces at every finite stage are identical. Both systems are equivariant for the same simultaneous permutation action. The one- and two-input limits give the required continuous ranks. In the first system, for any fixed finite expression there are finitely many patterns of threshold comparisons and each pattern probability converges to its continuous value. In both systems the finite stage line versus outside split holds for all constructions. Passing to the same endomorphism rank limit preserves their dimensions. Thus the comparison does not rely on identifying merely isomorphic median steps after the fact.

Write $b=13/64$, $w=3/64$ and $t=5/32$ for the common median triple intersection, each individual mixed scalar type, and the number of triangles divided by dimension. In the magnitude construction each of the three median steps independently survives the upper quartile cutoff with probability $1/2$, and otherwise becomes zero. Its triple intersection and sum are
$$
 B_1=b/8=13/512,\qquad D_1=(3/2+9/4+1-b)/8=291/512 .
$$
In the digit construction, the three spaces are $U_i\otimes U_i$ on the first two factors. Their intersection has fraction $b^2$ since membership forces membership in the common intersection in each factor separately. Split the first factor into types. A singleton contributes $1/2$ of its dimension and a pair contributes $3/4$. The full scalar contributes $1-b$. For a triangle the map from the three second-factor subspaces to the two coordinates sends $(x,y,z)$ to $(x+z,y+z)$. Its kernel has the rank of their common intersection. Hence
$$
 B_2=b^2=169/4096,\qquad
 D_2=3w(1/2+3/4)+b(1-b)+t(3/2-b)=2213/4096.
$$
The spreads $D_1-B_1=139/256$ and $D_2-B_2=511/1024$ differ by $45/1024$. This proves the theorem.

**Interpretation.** A snapshot and all pair readings do not predict how the third reading behaves above the snapshot. The extra information in the example is how the next refinement is attached to the first one. This is a mathematical non-identifiability result. There is no claim of physical memory in a molecule.

**Boundary.** In the magnitude construction a scalar type containing exactly one of the three readings already gives different sums for different pairs on a positive-measure set. For example the sum of the two negative scores is strictly below the sum involving the positive score when the negative scores are equal in magnitude, and this persists on an open neighborhood. This contradicts the common line sum required by (O5). The digit construction has the corresponding first-bit sign obstruction. These results resolve the independence target for the specified generators. They leave the full sum constraint open.

## Arithmetic checks on the restricted positive generators

For the finite-block magnitude version, the [local proof for two bits](previous/ARITHMETIC.md) applies with $2$ replaced by the block dimension $D$ in the fibre dimension and index normalizations, and with $D$ scores per fibre. The arguments for the local structure, specialization, lattice map and reduction use finite dimension, the integral frame and reciprocal dimension normalization. For example the averaged exponent formula now reads $\operatorname{ind}(\lambda y)=D^{-1}\mathbb E\sum_{i=1}^D a_i$. The integral action permutes the direct summands and uses unimodular basis changes. Each point step reduces to its analogue in every characteristic by the tree-basis proof.

For the product inequality use a star tree basis in every primal summand and its dual basis in the corresponding dual. A primal edge vector is a coordinate vector or a signed difference of two. For an annihilator take the remaining coordinate vectors in the first case, or the sum of the two indicated vectors and the remaining coordinate vector in the second. In every case the maximal minors are zero or signed units. Block sums preserve this property because a nonzero maximal minor selects the correct number of rows from each block. Thus the sufficient product criterion at the end of [the local proof](previous/ARITHMETIC.md) applies to every allowed initial configuration of these restricted steps. The reduced spaces extend from prime-field spaces, giving the Frobenius image-rank identity. This gives arithmetic comparison on the positive generators only. The failure of the common sum still prevents an arithmetic object for the complete path family.
