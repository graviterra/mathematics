# The interface for the 123-vertex argument

[The checked matching](MATCHING.md) now implements this interface for a selected family satisfying Scarce and adds the private points of the uniquely marked faces. The full treatment of multiple private sites described below remains open.

The formal result [TernaryAt.routed_limit](../lean/TetraStereo/Combinatorics/TernaryRouting.lean#L46) takes a lattice configuration, a particular face F, its private point q, a finite set P of ternary residues, two functions and a set of at most four exceptional labels. Here is the proposed instantiation.

1. Construct the [palette](README.md#constructing-the-palette). Let read give the integral point selected for a residue, extended arbitrarily off P. Let ticket give the selected residue for each original vertex. Additional private points have no owner. Use a star for every tree in the [forest construction](palette.md#charging-every-lost-residue).
2. For every carrier with a unique private point, instantiate [TernaryAt](../lean/TetraStereo/Combinatorics/TernarySaturation.lean#L15). The unique point is additional. Any other selected point on that carrier is assigned to an original vertex on the carrier, which is exactly the budget condition. Every integral positive representation of a point gives the same carrier membership by the supporting form or the existing transfer lemma.
3. Take E to consist of the owners moved to a *different nonprivate* extension on the possible carrier with three noncollinear private sites. All these owners lie in its plane, so at most four occur.
4. Every remaining owner on F satisfies one of the [four alternatives](../lean/TetraStereo/Combinatorics/TernaryRouting.lean#L16). Unchanged originals satisfy the first. A nonroot in a star satisfies the second because its parent retains the shared residue and every carrier containing the replacement also contains its parent. A change to a private point of another carrier satisfies the third. A change to a pair site satisfies the fourth by taking the site itself as the binary witness. Both its carriers have a unique private point, hence the budgets in step 2. The four-dimensional bound is needed on each of those carriers.
5. Apply the theorem to obtain at most 137 residues. The count of 123 original owners and the private surplus forces M+E' ≤ 14, where E' is the sum of the excess counts in the written proof. Here E' is a number, distinct from the set of exceptional labels in step 3.

## Work still needed for a Lean theorem about L(5)

* Establish the 32-vertex cap or strengthen the geometric argument to use the kernel-checked cap of 33. The written cap of 32 comes from [Peng and Wu](https://doi.org/10.5281/zenodo.25066650).
* Formalize the site bounds at 123, including the two-carrier argument below. Prove the incidence lower bound, the [existence of a unique-private carrier](oneprivate.md) and the [ordinary-slot inequalities](slots.md) for the configurations under consideration.
* Apply the checked construction to the clean subset, supply the other colors and prove the five interface steps for the extended assignment. Combine the counts and exclude 123 using the existing bound of 123.

## Only pairwise localization is needed to control exceptional carriers

This short written reduction replaces an application of the full simultaneous section in the [incidence argument](../nextphase/note/incidence-next.md#at-most-one-exceptional-face). Use only the case of at most two selected carriers in [the localization proof](../nextphase/note/rank-five/four-carriers.md). In its notation a nonzero exterior coefficient would require the affine-on-faces space to have dimension at most 42. Its dimension for two carriers is at least 123 − 2(32 − 5) = 69. Even the cap of 33 gives 67. We still use the other interpolation inputs there.

Suppose A and B each have three distinct private sites. Take the fourth-power evaluation C₀ of the interior marker of a third carrier C. The three classes from A form a basis of the three-dimensional quotient, as do those from B by single-carrier interpolation. Take combinations A₀ and B₀ on their respective markers that represent the class of C₀. Write A₀ − C₀ and B₀ − C₀ uniquely in the independent old fourth-power rows, with coefficient vectors a and b. Pairwise localization gives zero coefficients outside A ∪ C and B ∪ C, respectively. Applying it to A₀ − B₀ gives a = b outside A ∪ B.

Choose c equal to a off A, equal to b off B, and zero on A ∩ B. These choices agree and vanish off C. Add the old rows weighted by c to C₀. The resulting tensor differs from each of A₀, B₀ and C₀ only by old rows on the respective carrier. Thus all three independent exposing forms annihilate it. The [individual annihilation lemma](https://github.com/graviterra/mathematics/blob/e6fd4bffee59e2d806eb7732c8f4ee22ed4501df/preprints/zakharov/interior-2026-12-16/lean/TetraStereo/Combinatorics/CubicIndividual.lean) applied at C would make the exposing form of A vanish at the private marker of C. That contradicts privacy. This argument avoids a four-carrier localization assumption for this step.

## What remains to certify the proposed 121 bound

The [arithmetic contradiction](../lean/TetraStereo/Combinatorics/TernaryBudget.lean) starts after the geometric estimates. The shortest route here is the [weighted argument](BOUND121.md). The [47-module replay](../evidence/delta.log) does not certify that chain end to end.

1. Establish the four-dimensional cap and cubic threshold used in this argument, then the quartic independence, one- and two-carrier localization and interpolation inputs. Verify the at-most-one saturated private family argument.
2. Derive the local added-rank bound and closure. Prove the reduction to six points in general position and reconstruct the curve in [the local proof](FIVE.md). The [sign-flip result](../lean/TetraStereo/Combinatorics/TernaryCurve.lean) applies after establishing the polynomial sign model and exposure criterion.
3. Derive the two palette inequalities, including the rank-three payment, the admissible-palette endpoint argument and the per-carrier outside counts. Prove the binary surplus accounting and the finite [tetrahedron calculation](AB/PAYMENT.md) for exact pairs.
4. Derive the incidence inequality, the ordinary and exceptional profiles and equation (1) of the 121 note on actual finite sets. Instantiate the arithmetic contradiction and pass to larger configurations by taking subsets.

An improvement at 121 would need additional geometry. The ambient quartic quotient then has dimension five, so the local rank-four input requires a new argument or a replacement.
