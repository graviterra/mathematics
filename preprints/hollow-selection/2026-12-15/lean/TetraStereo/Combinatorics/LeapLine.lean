import Mathlib.Combinatorics.HalesJewett
import TetraStereo.KernelOnly

/-! # A finite family of lines forcing a monochromatic copy -/
namespace EmptySimplex.Leap

theorem line_exists (A K : Type) [Fintype A] [Fintype K] :
    ∃ (ι : Type) (_ : Fintype ι), ∀ C : (ι → A) → K,
    ∃ l : Combinatorics.Line A ι, l.IsMono C :=
  Combinatorics.Line.exists_mono_in_high_dimension A K

assert_kernel_only line_exists
end EmptySimplex.Leap
