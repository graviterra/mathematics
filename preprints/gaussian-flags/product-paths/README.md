# One Gaussian geometry for overlapping sets of coordinates

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

A coin, a dial and a switch share a table. You observe the coin and the dial. I observe the dial and the switch. We need to be able to compare our readings without treating the shared dial as two independent copies. Adding an unused fourth object should leave every comparison unchanged.

**The quantity to carry between descriptions is the rank of each finite expression.** Even when the coordinate changes used for different comparisons have never been made to agree as maps, their ranks agree on overlaps. Those ranks determine a unique global rank table. Realizing that table gives one geometry and one reading per path, across all finite supports.

[Rank gluing](lean/TetraStereo/Combinatorics/ScopeGlue.lean#L59) · [Path classes and their readings](lean/TetraStereo/Combinatorics/ScopeQuotient.lean#L50) · [Disjoint addition](lean/TetraStereo/Combinatorics/ScopeGlobal.lean#L17) · [Exact independence](lean/TetraStereo/Combinatorics/ScopeIndependent.lean#L40) · [Replication](lean/TetraStereo/Combinatorics/ScopeReplication.lean#L30)

## The theorem and its inputs

Fix a [signed table satisfying the primitive tests](../signed-selection/) and one [coding clock](../alphabet-routes/). The set of coordinates may be infinite. Each coordinate has a finite, nonempty alphabet. A path on a finite set of coordinates forgets information by merging groups of outcomes. At each time all groups have the same size. A reading is a decreasing family of subspaces, one for every real threshold.

To express a path on a larger support, retain each added coordinate through time zero and forget it strictly afterward. Two descriptions represent the same path when they agree on some common enlargement. [Lean proves that the reading descends to these classes](lean/TetraStereo/Combinatorics/ScopeQuotient.lean). No preferred support or fixed ambient system of bit positions is needed.

For paths with disjoint supports the product path satisfies

$$
F(x+y)=F(x)\boxplus F(y).
$$

This equality holds in one represented geometry. Take two subspaces defined by expressions on disjoint sets of coordinates. Form the space of matrices whose columns lie in the first subspace and whose rows lie in the second. Its normalized dimension is exactly the product of the two normalized dimensions. The [limit statement](lean/TetraStereo/Combinatorics/ScopeIndependent.lean#L70) even permits different disjoint sets at each approximation stage. Every pair of readings has a centered joint Gaussian law in the rank sense. That statement concerns pairs. It does not assert a single classical joint distribution for the entire family.

## Why the construction works

1. **Preserve a whole comparison at once.** A bijection of finite alphabets induces [one rank action](lean/TetraStereo/Combinatorics/ProductAny.lean) for all the readings. The [product rule](lean/TetraStereo/Combinatorics/ProductReading.lean) splits a joint observation into the ordered sum of the component readings by a single action chosen before any paths. Negative times require [preserving agreement outside each block](lean/TetraStereo/Combinatorics/BundleMotion.lean). Ties and arbitrary orders of the times are allowed.
2. **Remove the unused coordinates.** The added block has [zero reading](lean/TetraStereo/Combinatorics/ProductZero.lean). The same action works for both padded inputs and their joint observation, so it cancels from their addition equation. [All matrix tests](lean/TetraStereo/Combinatorics/ProductSupport.lean) retain their ranks under enlargement, including at threshold zero.
3. **Assemble the global table.** Every expression has finite support. Evaluate it on any larger finite set. Two choices give the same rank by comparing both with their union. Each rank axiom involves finitely many expressions and can be verified inside one such set. The [uniqueness statement](lean/TetraStereo/Combinatorics/ScopeGlue.lean#L80) is about the values of the table. The [realization](lean/TetraStereo/Combinatorics/ScopeFlags.lean) uses these values for the cuts and their intersections.
4. **Recover addition from distances.** To test whether a proposed reading is the sum of two others, compare its distances to the doubled inputs. The midpoint inequality forces the answer. The [equivalence goes both ways](lean/TetraStereo/Combinatorics/ScopeGeometry.lean#L55). This transfers actual equations from finite charts to the global geometry.
5. **Keep disjoint blocks independent.** A [single motion](lean/TetraStereo/Combinatorics/ScopeLanes.lean) moves both families to separate bit positions while preserving mixed tests. Applying the primitive product law to this joint comparison proves independence, including when names on either side overlap among themselves.

## What else survives

- [Pairings and time shifts](lean/TetraStereo/Combinatorics/ScopeMetric.lean) use entropy in bits. For paths on a common chain the covariance is the sum of the products of their loss times weighted by the base-two logarithms of the digit sizes. Adding a common real delay on a fixed support preserves distances even for incomparable paths.
- [Replication](lean/TetraStereo/Combinatorics/ScopeReplication.lean) compares actual product paths on two supports. A block copied q times has its times divided by the square root of q. The two whole-alphabet bijections must work simultaneously for every column and the indicated path comparisons must hold. Within that scope every tested real-threshold expression with rational matrices preserves rank.
- [Relabelings](lean/TetraStereo/Combinatorics/ScopeAction.lean#L42) that preserve the ranks of each finite family on some common support form a group acting on the global rank table.

## Why the distinction matters

In [Example 3.7 of *Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=10), two paths forget the same fair bit at times +1 and −1. Their Gaussian readings have correlation −1. Add a second bit that both paths forget at time zero. A calculation based only on the amount of information remaining now gives 0. Its hypothesis has failed. Between times 0 and +1 the first path retains only the first bit. Between −1 and 0 the second path retains only the second bit. Neither observation determines the other.

Here we can compute a test on the original support, then carry its rank to every larger support. This also works for tests involving many readings at once. Agreement of just the pairwise covariances would give us no such argument.

## Relation to earlier work

The [Alpöge–Anonymous–Claude development](https://math.mit.edu/~drew/alpoge-anon-claude/) already treats [mixed alphabets and represented Gaussian models](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/names/renames.tsv#L752-L753). The [padding convention](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=8) and [the limitation of a fixed-support model](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=12) also appear in the earlier account. Compatible ranks on a direct limit occur in [Ara and Claramunt, §4](https://arxiv.org/pdf/1902.06476#page=18). For the midpoint argument, compare [Cornut, Proposition 6](https://arxiv.org/pdf/1703.08047#page=11) in the finite-length setting.

This package proves the compatibility required by this particular construction. It checks every finite expression under enlargement and recovers exact addition without requiring the local changes of coordinates to compose. Historical priority for this proof route remains unestablished.

## What remains

The construction is conditional on the signed input. [Constructing harmonic witnesses from a supplied score geometry](../harmonic-witnesses/) leaves the derivation of that geometry from the external representation open. The [path axioms in Definition 4.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11) also require connecting the prescribed ambient symmetries and replication data to these finite comparisons. General paths may have unequal group sizes. The proof here covers equal groups at each time. It establishes no general converse from equality of readings to equality of path classes.

## Verification

[Lean source](lean/TetraStereo/Combinatorics/) · [Kernel log](evidence/kernel.log) · [Combined replay archive](reproduction.zip)

All 44 modules passed focused Lean builds and kernel replays. The 171 axiom reports use only propext, Classical.choice and Quot.sound. The archive includes the nine preceding packages. After extraction, use a prepared Stereolib checkout with the pinned dependencies. The first replay command checks plans. The second runs the individual targets under the aggregate memory limit.

```sh
cd product-paths
sha256sum --quiet -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

Set REPLAY_TMPDIR to choose the scratch filesystem and LEAN_PACKAGE_CACHE to select a prepared dependency cache.
