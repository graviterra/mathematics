import TetraStereo.Combinatorics.UniversalMolDistancePlane
import TetraStereo.Combinatorics.UniversalMolSpatialPencil

/-! # Rational normal directions for a spatial hinge

For a direction with nonzero projection into the xy plane the first
normal rotates that projection through a right angle and the second
is its cross product with the direction. For a vertical axis use the
coordinate axes directly. Neither normalization nor radicals are needed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open Five HexagonStrip
open scoped InnerProductSpace

def normalA (d : Fin 3 → ℚ) : Fin 3 → ℚ :=
  if d 0 = 0 ∧ d 1 = 0 then ![1,0,0] else ![-d 1,d 0,0]

def normalB (d : Fin 3 → ℚ) : Fin 3 → ℚ :=
  if d 0 = 0 ∧ d 1 = 0 then ![0,1,0]
  else ![-d 2*d 0,-d 2*d 1,d 0^2 + d 1^2]

theorem basis_ok (d : Fin 3 → ℚ) (_nz : xyz d ≠ 0) :
    xyz (normalA d) ≠ 0 ∧ xyz (normalB d) ≠ 0 ∧
    ⟪xyz d,xyz (normalA d)⟫_ℝ = 0 ∧ ⟪xyz d,xyz (normalB d)⟫_ℝ = 0 ∧
    ⟪xyz (normalA d),xyz (normalB d)⟫_ℝ = 0 := by
  by_cases h : d 0 = 0 ∧ d 1 = 0
  · rw [normalA,normalB,if_pos h,if_pos h]
    refine ⟨fun e => ?_,fun e => ?_,?_,?_,?_⟩
    · have bad := congrArg (fun p : V => p 0) e
      simp [xyz] at bad
    · have bad := congrArg (fun p : V => p 1) e
      simp [xyz] at bad
    all_goals simp [xyz,PiLp.inner_apply,Fin.sum_univ_three,h.1,h.2]
  rw [normalA,normalB,if_neg h,if_neg h]
  refine ⟨fun e => ?_,fun e => ?_,?_,?_,?_⟩
  · have u := congrArg (fun p : V => p 0) e
    have v := congrArg (fun p : V => p 1) e
    simp [xyz] at u v
    exact h ⟨v,u⟩
  · have bad := congrArg (fun p : V => p 2) e
    have val : ((d 0^2 + d 1^2 : ℚ) : ℝ) = 0 := bad
    have zero : d 0^2 + d 1^2 = 0 := by exact_mod_cast val
    obtain ⟨x,y⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp zero
    exact h ⟨sq_eq_zero_iff.mp x,sq_eq_zero_iff.mp y⟩
  all_goals
    simp [xyz,PiLp.inner_apply,Fin.sum_univ_three]
    ring

assert_kernel_only basis_ok
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
