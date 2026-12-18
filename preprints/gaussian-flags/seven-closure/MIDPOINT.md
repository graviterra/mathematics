# What lies halfway between two Gaussian flags?

Choose two readings in the [seven-reading model](SEVEN.md). Each real cutoff gives a rational subspace. As the cutoff rises the space shrinks. The entire family of subspaces is a **flag**.

One can average two scores once the two flags share a coordinate system. Why should this give a geometric midpoint? A third flag can mix the directions in both systems, and all three need not have a common basis.

**One choice works for every third flag.** Lean proves that the midpoint is unique as a family of realized subspaces and that doubling it gives the continuous rectangle sum, even at a tie.

[Final Lean theorem](lean/TetraStereo/Combinatorics/SevenDistance.lean#L928) · [Explicit construction](lean/TetraStereo/Combinatorics/SevenDistance.lean#L675) · [Fresh replay](fresh-replay.log)

## The test

Fix a tail-containing ultrafilter on the natural numbers. For any two model flags $X,Y$, choose a common adapted binary basis. In this basis their weight lists are $w$ and a permutation of $v$. Average each corresponding pair of weights to obtain $M$. For **every** test filtration $P$ of the distinguished unary lattice, the result satisfies

$$
d(P,M)^2 \le \frac{d(P,X)^2+d(P,Y)^2}{2}-\frac{d(X,Y)^2}{4}.
$$

For instance, if the endpoints are two units apart and a test is one unit from both, the right side is zero. That test must coincide with the midpoint. The general inequality controls even tests far from the segment.

This is [Definition 2.6 of *Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=6) for the normalized rank geometry constructed here. Write $R$ for normalized rank. The [direct distance definition](lean/TetraStereo/Combinatorics/SevenDistance.lean#L273) integrates the rank lost when one cut is intersected with a shifted cut of the other flag.

$$
D(P,X)=\int_0^\infty \int_{\mathbb R}
\big[R(P_a)-R(P_a\cap X_{a-r})\big]\,da\,dr,
\qquad d(P,X)^2=2(D(P,X)+D(X,P)).
$$

Both nonnegative integrals are proved finite before their sum is read as a real number. Tests must decrease, have closed upper cuts, exhaust the space toward negative infinity, shrink to zero toward positive infinity, and have [finite weighted tails](lean/TetraStereo/Combinatorics/SevenDistance.lean#L156). The [order equivalence](lean/TetraStereo/Combinatorics/SevenDistance.lean#L900) checks the three limit conditions in the represented lattice. The test requires neither a Gaussian law nor a frame shared with either endpoint.

## How the proof handles a third flag

**1. Work one cut at a time.** Fix a cut $U$ of the outside test at a finite stage. For a set of coordinate slots $S$, let $f(S)$ be the normalized logarithmic size of the intersection of $U$ with the span of those slots. The rank identity gives

$$
f(A)+f(B)\le f(A\cap B)+f(A\cup B).
$$

Order the slots by the midpoint score. The [greedy construction](lean/TetraStereo/Combinatorics/SevenMidpoint.lean#L80) assigns nonnegative masses to the slots that sum to $f(S)$ on every upper cut of that score and dominate $f(S)$ on every other set. Thus the same masses give equality for the midpoint and bounds in the right direction for **both** endpoints. The outside cut need not be a coordinate subspace.

**2. Control the approximation.** Round scores on a grid of step $1/n$ clipped to $[-n,n]$. The [finite comparison](lean/TetraStereo/Combinatorics/SevenMidpoint.lean#L513) bounds the excess of the two endpoint contributions over twice the midpoint contribution by

$$
\frac{4+\|w\|^2+\|v\|^2+2\|(w+v)/2\|^2}{n},
$$

where the lists are in their common order. Crucially, the bound is uniform in the stage and the outside cut. The [fourth moment estimate](lean/TetraStereo/Combinatorics/SevenMidpoint.lean#L900) also controls products of rounded model scores. Their limiting inner product is the [dot product](lean/TetraStereo/Combinatorics/SevenMidpoint.lean#L1464).

**3. Let the two grids refine independently.** An outside test can have heavier tails than a Gaussian. A [finite Cauchy–Schwarz estimate](lean/TetraStereo/Combinatorics/SevenMidpoint.lean#L1203) controls mixed products using just the two self-products. It gives [joint convergence](lean/TetraStereo/Combinatorics/SevenMidpoint.lean#L1283). We can hold the test grid fixed while the score grid refines. The uniform error then vanishes. The resulting [inner product inequality](lean/TetraStereo/Combinatorics/SevenMidpoint.lean#L1527) and the squared norm of the average give the factor $1/4$.

**4. Recover the integral distance from rank alone.** For each finite grid there is a positive averaging rule with the prescribed rectangle probabilities. Taking an ultrafilter limit over finite sets of thresholds gives a finitely additive probability on the plane. Its values on compact sets define a Borel measure. [Expanding squares retain all the mass](lean/TetraStereo/Combinatorics/SevenDistance.lean#L108), and [left continuity recovers the closed rectangles](lean/TetraStereo/Combinatorics/SevenDistance.lean#L422). This constructs a joint law for each pair. Integrating the two shifted rank losses under that law counts the two triangular regions between the two scores. Twice their combined area is the squared difference. [Lean identifies the resulting integral with the grid distance](lean/TetraStereo/Combinatorics/SevenDistance.lean#L395).

**5. Check equality at ties.** If the distance vanishes, a [quantitative lower bound](lean/TetraStereo/Combinatorics/SevenMidpoint.lean#L1618) forces each cut at $s$ into every cut of the other flag at $t<s$. Closed cuts then give inclusion at the same threshold. Reversing the roles gives equality of subspaces. Testing a second proposed midpoint against the first proves [uniqueness](lean/TetraStereo/Combinatorics/SevenDistance.lean#L519).

## Scope and replay

Either endpoint can come from any binary frame with any three real weights, including zero, negative weights and repeated weights. Only the **test** ranges over all filtrations of the distinguished unary lattice. The construction does not assert the midpoint property for arbitrary pairs outside the model, or construct a full absolute shtuka. The [exact matrix independence theorem](lean/TetraStereo/Combinatorics/SevenModel.lean#L7244) uses the same unchanged model.

[Replay instructions](README.md#verification) · [Proof map](FORMAL.md) · [Download the reproduction package](reproduction.zip)
