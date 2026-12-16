import TetraStereo.Combinatorics.SilentResult
import TetraStereo.Combinatorics.LowResult
import TetraStereo.Combinatorics.NarrowBound
import TetraStereo.Combinatorics.SlotFlatSharp
import TetraStereo.Combinatorics.TwoBound

/-! # Excluding the 124-label endpoint for the five-dimensional constant

A single family of nonnegative exposing forms handles both branches.
At high rank the common quartic section gives a forbidden quadratic
relation. At low rank there are too few available parity classes.
The four-dimensional bound and double intersection bound are companion
results and are not assumptions of the interval theorem.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


theorem exclude_124 (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) : False := by
  obtain ⟨f,rules,pos⟩ := exists_normal_rules b
  exact low_excluded ho hu hn rules pos (high_excluded ho hu hn rules pos)

theorem upper_123 : L 5 ≤ 123 := by
  by_contra! hn
  letI : NeZero (L 5) := ⟨by omega⟩
  obtain ⟨X,h⟩ := lAttained 5
  obtain ⟨b,ho,hu⟩ := normalize h (by omega)
  exact exclude_124 ho hu hn

theorem interval_123 : 42 ≤ L 5 ∧ L 5 ≤ 123 := ⟨edel,upper_123⟩

assert_kernel_only exclude_124
assert_kernel_only upper_123
assert_kernel_only interval_123
assert_kernel_only upper_four_33
#print axioms Zakharov.Lattice.upper_four_33
#print axioms Zakharov.Lattice.interval_123
end Zakharov.Lattice
