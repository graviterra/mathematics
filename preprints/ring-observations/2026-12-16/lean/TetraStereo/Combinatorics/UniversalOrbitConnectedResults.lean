import TetraStereo.Combinatorics.UniversalOrbitFourthComparison
import TetraStereo.Combinatorics.UniversalOrbitSharpContact
import TetraStereo.Combinatorics.UniversalOrbitInverseOrder
import TetraStereo.Combinatorics.UniversalOrbitDirectStrict
import TetraStereo.Combinatorics.UniversalOrbitDirectWeak
import TetraStereo.Combinatorics.UniversalOrbitDirectZero
import TetraStereo.Combinatorics.UniversalOrbitFourthCap
import TetraStereo.Combinatorics.UniversalOrbitFourthDecision

/-! # Connected triene chains and their affine reading relations -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Assembly
open HexagonStrip Twist FM Circuit
open scoped InnerProductSpace
open Triple
open Motion.Delay
section

/-- The eight-ring witness has no prescribed input. An exact orientation
is unique, but a different field at least 1/4 away passes all affine
rows to the stated tolerance. The margin test also holds at the anchor. -/
theorem eight_rings :
    (∀ p, Fourth.Pinned 7 p 0 ↔ p = Fourth.path 8 0) ∧
    Safe 8 (Fourth.path 8 0) ∧
    ∃ p, Safe 8 p ∧ Fourth.Pinned 7 p ((1/2:ℝ)^131072) ∧
      1/4 ≤ dist p (Fourth.path 8 0) :=
  ⟨Fourth.unique, (Fourth.interior 8 (x := 0) le_rfl (by norm_num)).1,
    Fourth.path 8 (1/4),Fourth.eight.1,
    Fourth.unforced Fourth.eight.1.1 Fourth.eight.2 (by positivity),
    Fourth.separated 7 (by norm_num) le_rfl⟩

assert_kernel_only eight_rings
assert_kernel_only Chain.connected
assert_kernel_only Chain.valence
assert_kernel_only Chain.carbon_count
assert_kernel_only Chain.hydrogen_count
assert_kernel_only Chain.double_count
assert_kernel_only Chain.clearance
assert_kernel_only Chain.minimum_distance
assert_kernel_only Chain.closest_iff
assert_kernel_only Chain.Scaled.recover
assert_kernel_only Chain.ray_eq
assert_kernel_only Chain.observed_eq
assert_kernel_only Square.spec
assert_kernel_only Positive.spec
assert_kernel_only Direct.Strict.spec
assert_kernel_only Direct.Zero.spec
assert_kernel_only Direct.Weak.spec
assert_kernel_only bank_size
assert_kernel_only all_solutions
assert_kernel_only polynomial
assert_kernel_only feedback_iff
assert_kernel_only compact_total
assert_kernel_only Circuit.solveSystemM_spec
assert_kernel_only solveFeedbackM_spec
assert_kernel_only checkFeedbackM_spec
assert_kernel_only Replay.assignments
assert_kernel_only dichotomy
assert_kernel_only unmarked_dichotomy
assert_kernel_only Motion.coupled_work
assert_kernel_only Motion.common_trial
assert_kernel_only Motion.integrable
assert_kernel_only Motion.integration_decision
assert_kernel_only Motion.Delay.observable_iff
assert_kernel_only Motion.Delay.example_16
assert_kernel_only Motion.Delay.signed_upper
assert_kernel_only Motion.Delay.nineteen
assert_kernel_only Motion.Delay.inverse_iff
assert_kernel_only Motion.Delay.Fourth.range_iff
assert_kernel_only Motion.Delay.Fourth.extremal_iff
assert_kernel_only Motion.Delay.Fourth.oriented_iff
assert_kernel_only Motion.Delay.Fourth.lower
assert_kernel_only Motion.Delay.Fourth.depth_iff
assert_kernel_only Motion.Delay.Fourth.no_uniform_modulus
assert_kernel_only Motion.Delay.Fourth.global
assert_kernel_only Motion.Delay.Fourth.field_iff
assert_kernel_only Motion.Delay.Fourth.Algebraic.classification
assert_kernel_only Motion.Delay.Fourth.Algebraic.specialize
assert_kernel_only Motion.Delay.Fourth.Algebraic.jet_iff
assert_kernel_only Motion.Delay.Fourth.Algebraic.observed_iff
assert_kernel_only Motion.Delay.Fourth.Algebraic.dimension_iff
assert_kernel_only Motion.Delay.Fourth.Algebraic.obstruction
assert_kernel_only Motion.Delay.Fourth.Algebraic.test
assert_kernel_only Motion.Delay.Fourth.Algebraic.rational_spec
assert_kernel_only Motion.Delay.Fourth.Algebraic.examples
assert_kernel_only Motion.Delay.Fourth.Algebraic.observed_mixed_iff
assert_kernel_only Motion.Delay.Fourth.Algebraic.observed_cusp_iff
assert_kernel_only Motion.Delay.Fourth.Algebraic.mixed_represent
assert_kernel_only Motion.Delay.Fourth.Algebraic.cusp_represent
assert_kernel_only Motion.Delay.Fourth.Algebraic.parallel_surjection
assert_kernel_only Motion.Delay.Fourth.Algebraic.dimension
assert_kernel_only Motion.Delay.Fourth.Algebraic.same_solution
assert_kernel_only Motion.Delay.Fourth.Algebraic.different_exponents
assert_kernel_only Motion.Delay.Fourth.Algebraic.cusp_ratio
assert_kernel_only Motion.Delay.Fourth.Algebraic.cusp_linear
assert_kernel_only Motion.Delay.Fourth.Algebraic.attained
assert_kernel_only Motion.Delay.Fourth.Algebraic.analytic_iff_jet
assert_kernel_only Motion.Delay.Fourth.Algebraic.linear_misses
assert_kernel_only Motion.Delay.Fourth.Cusp.trial
assert_kernel_only Motion.Delay.Fourth.Cascade.realize_matched
assert_kernel_only Motion.Delay.Fourth.Cascade.global
assert_kernel_only Motion.Delay.Fourth.Cascade.lower
assert_kernel_only Motion.Delay.Fourth.Cascade.unique
assert_kernel_only Motion.Delay.Fourth.Cascade.optimal
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Assembly
