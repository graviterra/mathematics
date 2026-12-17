import TetraStereo.Combinatorics.UniversalMolDistanceMargin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Rational separating planes certify uncertain 3D tables

The tests use a unit score margin. Scaling the normal and threshold
together allows any positive rational margin. The permitted error is
measured on squared distances.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Five
variable {I : Type}

noncomputable def xyz (P : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (P i : ℝ)

def dQ (P Q : Fin 3 → ℚ) : ℚ := ∑ i, (P i - Q i)^2

theorem dQ_cast (P Q : Fin 3 → ℚ) : (dQ P Q : ℝ) = ‖xyz P - xyz Q‖^2 := by
  simp [dQ,xyz,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

def PlaneTest (P : I → Fin 3 → ℚ) (c : I → Bool) (a : Fin 3 → ℚ) (t K : ℚ) : Prop :=
  (∑ j, a j ^ 2) ≤ K^2 ∧
  ∀ i, if c i then t+1 ≤ ∑ j, a j * P i j else (∑ j, a j * P i j) ≤ t-1

variable [Fintype I]

instance (P : I → Fin 3 → ℚ) (c : I → Bool) (a : Fin 3 → ℚ) (t K : ℚ) :
    Decidable (PlaneTest P c a t K) := by
  unfold PlaneTest
  infer_instance

theorem strictSide_of_plane (P : I → Fin 3 → ℚ) (c : I → Bool) (a : Fin 3 → ℚ) (t K e : ℚ)
    (ok : PlaneTest P c a t K) (hk : 0 < K) (small : e*K^2 < 2) :
    StrictSide (fun i j => (dQ (P i) (P j) : ℝ) - e)
      (fun i j => (dQ (P i) (P j) : ℝ) + e) c := by
  have pos : 0 < (K : ℝ) := by exact_mod_cast hk
  apply strictSide_of_margin_K (fun i => xyz (P i)) c (innerSL ℝ (xyz a)) t 1 e K pos
  · rw [innerSL_apply_norm]
    have bound : ‖xyz a‖^2 ≤ (K : ℝ)^2 := by
      simp only [xyz,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
      exact_mod_cast ok.1
    exact le_of_sq_le_sq bound pos.le
  · exact zero_lt_one
  · intro i
    have dot : innerSL ℝ (xyz a) (xyz (P i)) = ((∑ j, a j * P i j : ℚ) : ℝ) := by
      simp [innerSL_apply_apply,PiLp.inner_apply,xyz,mul_comm]
    rw [dot]
    have hi := ok.2 i
    cases h : c i <;> simp [h] at hi ⊢ <;> exact_mod_cast hi
  · intro i j
    simp only [dQ_cast,le_refl,and_self]
  norm_num
  exact_mod_cast small

assert_kernel_only dQ_cast
assert_kernel_only strictSide_of_plane
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Five
