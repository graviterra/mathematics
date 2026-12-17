# All matrix columns on one projective line

**Theorem.** Over characteristic zero the equal-weight construction admits a limiting formula for arbitrary columns, thresholds and repeated directions in one block. For one row and a common threshold it recovers the [closed formula](SPIN.md). This is a written argument.

## Finite interpolation

Let H have dimension r over K of characteristic zero. Let V have dimension two, D positive, P = Sym^(D−1) V. For each of g distinct lines in V choose a generator eₐ. Write Qₐ(m) for the m-dimensional subspace of P divisible by eₐ^(D−m), or zero when m=0.

Take columns vᵢ in H with directions a(i) and multiplicities 0 ≤ mᵢ ≤ D. Define

    Z = Σᵢ vᵢ ⊗ Qₐ₍ᵢ₎(mᵢ),
    Uₐⱼ = span{vᵢ with a(i)=a and mᵢ ≥ j},     1 ≤ j ≤ D,
    cost(W) = D dim W + Σₐⱼ dim((Uₐⱼ + W)/W).

Then

    min_W cost(W) − r²(g+r) ≤ dim Z ≤ min_W cost(W)

over subspaces W of H. For each direction, splitting the nested Qₐ(j) decomposes its contribution into Uₐⱼ along each successive coordinate. The same description applies to arbitrary decreasing flags Uₐⱼ, by choosing a basis adapted to each flag. Projecting H onto H/W proves the upper bound.

### Full case

Suppose for every W,

    Σₐⱼ dim((Uₐⱼ + W)/W) ≥ D codim W.

Then Z has codimension at most gr². Choose an affine chart containing all g directions, possible since K is infinite, with coordinates tₐ. A functional λ on H ⊗ P corresponds to an H*-valued polynomial F of degree < D by F(t)(v)=λ(v ⊗ (e+tf)^(D−1)) for chart basis e,f. This is invertible since binomial coefficients are nonzero. Annihilating Z requires F(vᵢ) to vanish at tₐ₍ᵢ₎ to order at least mᵢ by differentiation.

Suppose a nonzero solution has degree < D−gr. Let W be the common kernel of its coefficient covectors, s = codim W ≥ 1. Then v ↦ F(v) identifies H/W with an s-dimensional polynomial space. The Wronskian of any basis is nonzero. Indeed eliminate to distinct increasing degrees. Its leading determinant is a nonzero Vandermonde in the degrees times the leading coefficients. Changing basis changes it by a nonzero scalar. Its degree is strictly below s(D−gr).

At tₐ choose a basis of H/W adapted to the projected flag. A vector in the jth step gives vanishing to order at least j because it lifts to Uₐⱼ. Their orders sum to at least Σⱼ dim((Uₐⱼ + W)/W). The determinant of derivatives loses at most s(s−1)/2 in total order per point. Summing over the g points gives order at least Ds−gs(s−1)/2, a contradiction. Thus the top gr coefficient vectors determine the solution, giving the codimension bound, immediate also for D ≤ gr.

### Sparse case

Suppose Σₐⱼ dim(Uₐⱼ ∩ W) ≤ D dim W for all W. Tight subspaces are closed under sums by supermodularity of the left side. Unless H is tight, choose v outside the largest tight subspace. Add a new direction with one column v whose multiplicity is the smallest slack among subspaces containing v. This integer lies between 1 and D by testing Kv. Sparsity persists and the largest tight subspace grows strictly. At most r new directions suffice. Once H is tight the full case applies by subtraction. Removing the added columns loses at most their total multiplicity, proving the lower bound Σₐⱼ dim Uₐⱼ − r²(g+r).

### General case

Choose W minimizing cost. Intersecting the flags with W gives a full case inside W, by comparison with subspaces of W. Projecting onto H/W gives a sparse case by comparison with superspaces. The inside contribution lies in Z, and the outside contribution is its projection. Add the two bounds, using (dim W)² + (codim W)² ≤ r².

## Gaussian limit

Use the model and decomposition of [SPIN](SPIN.md). For threshold bᵢ in column i put pᵢ equal to (1+(B−bᵢ)/R)/2 clipped to [0,1], with B standard normal and R an independent three-dimensional Gaussian radius. The expected normalized rank tends to

    E min_W [ dim W + Σₐ ∫₀¹ dim((W + span{vᵢ : a(i)=a, pᵢ ≥ t})/W) dt ].

Indeed in each summand D=d+1 the formula with pᵢ=mᵢ/D equals the normalized cost. The error tends to zero since D tends to infinity in probability and the normalized ranks are bounded. The minimum is continuous in the proportions: moving one cutoff changes every cost by at most that displacement. Thus joint convergence gives the stated expectation. For distinct directions the minimum simplifies to min_J (rank(vⱼ for j in J) + Σᵢ outside J pᵢ), since W may be shrunk to the span of the columns it contains.

This result concerns one common block with equal tensor weights. It does not settle independent replication schedules on several blocks, nor ranks in positive characteristic.
