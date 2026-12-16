import TetraStereo.Combinatorics.UniversalRecoverResults
import TetraStereo.Combinatorics.UniversalRecoverScaled
import TetraStereo.Combinatorics.UniversalRecoverFourSites
import TetraStereo.Combinatorics.UniversalRecoverFolds

/-! # Four-count recovery, all-times obstructions and affine test arity -/
namespace TetraStereo.Combinatorics.Universal.Recover


/- The first block has no extra number-theory hypothesis. Full recovery
refers to the period label among 2, 3, 5 and 7 under a fixed corruption.
These statements concern discrete observations, not chemical feasibility. -/
assert_kernel_only Intrinsic.Palette.retention
assert_kernel_only Intrinsic.Palette.balance
assert_kernel_only Intrinsic.within_between
assert_kernel_only Intrinsic.spread_witnesses
assert_kernel_only Intrinsic.traffic_iff_mom
assert_kernel_only Intrinsic.Collision.Full.twelve
assert_kernel_only Intrinsic.Collision.Full.entire_record
assert_kernel_only Intrinsic.Collision.Full.no_decoder
assert_kernel_only Intrinsic.AffineTest.three_iff
assert_kernel_only Intrinsic.AffineTest.first_difference
assert_kernel_only Critical.schedule_exists
assert_kernel_only Critical.distinct
assert_kernel_only Intrinsic.Scaled.lower
assert_kernel_only Intrinsic.Scaled.full_lower
assert_kernel_only Intrinsic.Scaled.full_upper
assert_kernel_only Intrinsic.Scaled.four_1470
assert_kernel_only Intrinsic.Scaled.full_1470

/- These implications take Critical.ThreeSquares as a hypothesis. -/
assert_kernel_only Critical.matchedWords
assert_kernel_only Intrinsic.Scaled.exact_radius
assert_kernel_only Intrinsic.Scaled.all_sizes

/- The averaged moment calculation for the all-times subsequence.
The CRT family and limit argument remain separate from this identity. -/
assert_kernel_only Fold.solve
assert_kernel_only Fold.equal_folds

end TetraStereo.Combinatorics.Universal.Recover
