import TetraStereo.Combinatorics.UniversalErasureMissing
import TetraStereo.Combinatorics.UniversalErasureKinkTail

/-!
# Which part of a missing clock is recoverable?

The three-sample and slope tests use the exact deterministic hinge model.
The asymptotic results take the undeleted score expansion as a hypothesis.
The calibrated signature theorem also assumes the integrated explicit formula.
-/
namespace TetraStereo.Combinatorics.Universal.Erasure
assert_kernel_only Echo.detect
assert_kernel_only Echo.noisy
assert_kernel_only Echo.tail_unique
assert_kernel_only Echo.kink_jump
assert_kernel_only Echo.kink_iff
assert_kernel_only Echo.RootTail.identifies
assert_kernel_only Crossing.balance
assert_kernel_only Balance.sharp
assert_kernel_only Clocks.first_limit
assert_kernel_only Clocks.tail_zero
assert_kernel_only Clocks.loss_uniform
assert_kernel_only Clocks.erasure_law
assert_kernel_only Clocks.sparse_iff
assert_kernel_only finite_density
assert_kernel_only remove_two
assert_kernel_only replay
assert_kernel_only signature
assert_kernel_only erased_signature
end TetraStereo.Combinatorics.Universal.Erasure
