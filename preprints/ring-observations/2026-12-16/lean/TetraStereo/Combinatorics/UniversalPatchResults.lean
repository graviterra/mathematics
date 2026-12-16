import TetraStereo.Combinatorics.UniversalPatchFrameRegionSimplex
import TetraStereo.Combinatorics.UniversalPatchGraph
import TetraStereo.Combinatorics.UniversalPatchStrict
import TetraStereo.Combinatorics.UniversalPatchTriene

/-! # A common oriented normal across registered rational ring geometries

The exact cubic schedule concerns the closed positive carrier test.
For mixed strict readings we prove a witness bound and positive
semidecision. The explicit one-pass gap in the companion note has
a separate mathematical proof.
-/
namespace TetraStereo.Combinatorics.Universal.Patch

assert_kernel_only boundary
assert_kernel_only circle_connected
assert_kernel_only circle_sample
assert_kernel_only hits_mem
assert_kernel_only choose_pair
assert_kernel_only size
assert_kernel_only complete
assert_kernel_only unit
assert_kernel_only Sign.nonneg_iff
assert_kernel_only Sign.valid_iff
assert_kernel_only Root.read_iff
assert_kernel_only inspect_iff
assert_kernel_only hit
assert_kernel_only solve_spec
assert_kernel_only none_iff
assert_kernel_only rows_iff
assert_kernel_only run_spec
assert_kernel_only cubic
assert_kernel_only returns
assert_kernel_only rejects
assert_kernel_only degree
assert_kernel_only read_iff
assert_kernel_only find_spec
assert_kernel_only find_some
assert_kernel_only find_none
assert_kernel_only Ensemble.decision
assert_kernel_only Strict.uniform
assert_kernel_only Strict.dyadic
assert_kernel_only Strict.witness
assert_kernel_only Frame.triene_region
assert_kernel_only Frame.triene_unique_iff
assert_kernel_only sharp
assert_kernel_only Frame.forced
assert_kernel_only Frame.output

-- Executable checks supplement the kernel theorems above.
#guard (find [Frame.pos] Frame.requests).out.isSome
#guard (find [Frame.pos] (Frame.requests.map fun r =>
  { r with margin := 1/3 + 1/10^40 })).out.isNone
#guard (find [Frame.pos] Frame.requests).steps = findCost 1 3

end TetraStereo.Combinatorics.Universal.Patch
