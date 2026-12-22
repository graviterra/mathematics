import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassFlow
import Mathlib.Tactic.Abel

/-!
# Error of one first-order split update
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Shear

open Set Filter
open scoped Topology


open Metric Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H G : X → X} {f : ℝ → X} {h t R A B : ℝ} {K : NNReal}


def step (H G : X → X) (h : ℝ) (x : X) : X := x + h • H x + h^2 • G x

theorem drift (d : ∀ t, HasDerivAt f (H (f t)) t)
    (hb : ∀ r ∈ Icc (0:ℝ) 1, ‖H (f r)‖ ≤ B) (hk : LipschitzOnWith K H (closedBall 0 R))
    (hf : ∀ r ∈ Icc (0:ℝ) 1, f r ∈ closedBall 0 R)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (he : t+h ≤ 1) :
    ‖f (t+h) - (f t + h • H (f t))‖ ≤ K*B*h^2 := by
  have sub : Icc t (t+h) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ht he
  have a : t ∈ Icc (0:ℝ) 1 := ⟨ht,by linarith⟩
  have b : t+h ∈ Icc t (t+h) := right_mem_Icc.mpr (by linarith)
  have pB : 0 ≤ B := (norm_nonneg _).trans (hb t a)
  have hv (s : ℝ) (hs : s ∈ Ico t (t+h)) : ‖H (f s) - H (f t)‖ ≤ K*B*h := by
    have h' := Ico_subset_Icc_self hs
    have h₁ := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r (_ : r ∈ Icc t (t+h)) => (d r).hasDerivWithinAt)
      (fun r h => hb r (sub (Ico_subset_Icc_self h))) s h'
    have h₂ := hk.dist_le_mul (f s) (hf s (sub h')) (f t) (hf t a)
    rw [dist_eq_norm,dist_eq_norm] at h₂
    rw [mul_assoc]
    exact h₂.trans (mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) pB)) (by positivity))
  have r := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => f s - s • H (f t)) (f' := fun s => H (f s) - H (f t))
    (fun s (_ : s ∈ Icc t (t+h)) => HasDerivAt.hasDerivWithinAt
      (by simpa using (d s).sub ((hasDerivAt_id' s).smul_const (H (f t))))) hv (t+h) b
  rw [show f (t+h) - (f t + h • H (f t)) =
      f (t+h) - (t+h) • H (f t) - (f t - t • H (f t)) by rw [add_smul]; abel]
  exact r.trans (le_of_eq (by ring))


assert_kernel_only drift

end TetraStereo.Engine.RingSaddle.Passage.Shear
end
