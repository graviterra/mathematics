import TetraStereo.Combinatorics.WideTriangle
import TetraStereo.Combinatorics.GeoClassThree
import TetraStereo.Combinatorics.GeoPlaneBase

/-!
# Unconditional stabilization in dimension four

A counterexample would project to a doubled triangle. Every comparison
lies on one of its occupied three-level edges. Each such edge forces a
local height direction. Three directions in a two-dimensional space admit
simultaneous integral specialization.
-/
namespace Zakharov
open Family
open scoped Classical

theorem Family.base_range {d n k : ℕ} {f : Family (d+1) n}
    (B : Base f k) (st : Stabilizes d) (hn : L (d+1) < n) :
    2 ≤ k ∧ k < d := by
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; exact lt_of_le_of_lt (L_positive _) hn)
  have h := B.positive
  have h1 : k ≠ 1 := by
    rintro rfl
    exact B.failure_lower hn st
  exact ⟨by omega,lt_of_not_ge (fun h => hn.not_ge (high B h))⟩

theorem stable_four : Stabilizes 4 := by
  apply test_dimension
  intro f
  obtain ⟨k,⟨B⟩⟩ := f.integral_base 0
  have hr := base_range B stable_three (Nat.lt_succ_self _)
  obtain rfl : k = 2 := by omega
  obtain ⟨_,_,fr,ht,hm⟩ := B.triangle stable_two stable_three (Nat.lt_succ_self _)
  obtain ⟨S,hg,hc⟩ := f.triangle_cover B.b fr ht hm
  exact f.threePatches B.b B.mem B.free S hc hg

assert_kernel_only Family.base_range
assert_kernel_only stable_four
end Zakharov
