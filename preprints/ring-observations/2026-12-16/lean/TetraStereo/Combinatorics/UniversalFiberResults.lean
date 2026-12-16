import TetraStereo.Combinatorics.UniversalFiberNetwork
import TetraStereo.Combinatorics.UniversalFiberPeak
import TetraStereo.Combinatorics.UniversalFiberSensors
import TetraStereo.Combinatorics.UniversalGermGraph
import TetraStereo.Combinatorics.UniversalGermOptimum
import TetraStereo.Combinatorics.UniversalGermReplay

/-! # What changes when a ring query hides scalar variables?

The finite-pose runtime accounts for arithmetic operations. The conic
projection is formalized through scalar elimination. The general conic
sampling and degree-six upper bounds are written proofs. The sharp ring,
including its degree-six endpoint and degree-twelve direction, is checked
below, as are the circuit semantics for independently oriented copies.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber

assert_kernel_only Germ.failure
assert_kernel_only Germ.cubic
assert_kernel_only Germ.Ensemble.decision
assert_kernel_only Germ.optimum

assert_kernel_only controlled_iff_changes
assert_kernel_only universal_samples_iff
assert_kernel_only realizable_solver
assert_kernel_only eight
assert_kernel_only star_cover
assert_kernel_only star_sample
assert_kernel_only path_not_controlled

assert_kernel_only FM.in_field
assert_kernel_only FM.sensors
assert_kernel_only Island.hexaene_exact
assert_kernel_only Island.hexaene_degrees
assert_kernel_only Island.hexaene_no_rational
assert_kernel_only Opt.optimum
assert_kernel_only Opt.unique_direction
assert_kernel_only Opt.no_star

assert_kernel_only Gate.hexaene_exact
assert_kernel_only Gate.degree
assert_kernel_only Gate.exponential
assert_kernel_only Gate.inverse_network
assert_kernel_only Circuit.program_count
assert_kernel_only Gate.universal
assert_kernel_only Gate.feasible
end TetraStereo.Combinatorics.Universal.Patch.Fiber
