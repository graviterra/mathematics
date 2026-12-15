import TetraStereo.Combinatorics.EmptySimplexLattice
import TetraStereo.Combinatorics.EmptySimplexClassification
import TetraStereo.Combinatorics.EmptySimplexDilations
import TetraStereo.Combinatorics.EmptySimplexNine
import TetraStereo.Combinatorics.EmptySimplexCapArithmetic

/-!
# Empty simplices, counting functions and the cyclicity deficit

The entry checks below include all main results of the accompanying formalization.
The cap arithmetic uses explicit hypotheses on the external mask data. For the
702-dimensional variant, the three aggregate integer weights are external inputs.
-/
namespace EmptySimplexCapArithmetic

theorem cyclic_arithmetic {size : ℕ}
    (h : size = 1173120 * 12^7 * 112^110 +
      157692622873 * 12^8 * 112^109 + 14489600 * 12^9 * 112^108) :
    22204097937929^702 < size * (10^13)^702 := by
  rw [h]
  decide +kernel
end EmptySimplexCapArithmetic

assert_kernel_only EmptySimplex.edge_quotient
assert_kernel_only EmptySimplex.clear_iff
assert_kernel_only EmptySimplex.point_count
assert_kernel_only EmptySimplexGenerators.generators_iff
assert_kernel_only EmptySimplex.maximum_iff
assert_kernel_only EmptySimplex.exists_maximum
assert_kernel_only EmptySimplexPacking.layers_iff
assert_kernel_only EmptySimplex.rank_iff_safe
assert_kernel_only EmptySimplex.Contraction.weak_bound
assert_kernel_only EmptySimplex.ordinary
assert_kernel_only EmptySimplex.logarithmic
assert_kernel_only EmptySimplex.leading
assert_kernel_only EmptySimplex.strict_upper
assert_kernel_only EmptySimplex.uniform
assert_kernel_only EmptySimplex.short
assert_kernel_only EmptySimplex.high_dilations
assert_kernel_only EmptySimplex.sharp_even
assert_kernel_only EmptySimplex.sharp_odd
assert_kernel_only EmptySimplex.two_factors_even
assert_kernel_only EmptySimplex.two_factors_odd
assert_kernel_only EmptySimplexArc.even
assert_kernel_only EmptySimplexArc.odd
assert_kernel_only EmptySimplexRigidity.even_rigidity
assert_kernel_only EmptySimplexRigidity.ordinary_form
assert_kernel_only EmptySimplexRigidity.five_rigidity
assert_kernel_only EmptySimplexFive.two_numerators
assert_kernel_only EmptySimplexFive.classification
assert_kernel_only EmptySimplexFive.sixth_test
assert_kernel_only EmptySimplexCapArithmetic.exists_mixed
assert_kernel_only EmptySimplexCapArithmetic.cyclic_arithmetic
