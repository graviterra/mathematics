import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeLocal

/-!
# A global estimate without assuming numerical trajectories bounded
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Shear

open Set Filter
open scoped Topology


open Metric Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H G : X → X} {f : ℝ → X} {h t R A B : ℝ} {K : NNReal}


theorem small_bound (ha : 0 ≤ A) (hh : 0 ≤ h) (he : t ≤ 1) :
    A*h*t*exp (K*t) ≤ A*h*exp K := by
  have h₁ := mul_le_of_le_one_right (by positivity : 0 ≤ A*h) he
  have h₂ := mul_le_of_le_one_right (show 0 ≤ (K:ℝ) by positivity) he
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr h₂) (exp_pos _).le (by positivity)

theorem iterate_bound {D : ℝ} (d : ∀ t, HasDerivAt f (H (f t)) t)
    (hb : ∀ r ∈ Icc (0:ℝ) 1, ‖H (f r)‖ ≤ B) (hk : LipschitzOnWith K H (closedBall 0 (R+1)))
    (hf : ∀ r ∈ Icc (0:ℝ) 1, ‖f r‖ ≤ R)
    (hg : ∀ x ∈ closedBall (0:X) (R+1), ‖G x‖ ≤ D)
    (ha : 0 ≤ K*B + D) (hh : 0 ≤ h) (he : (K*B+D)*h*exp K ≤ 1)
    (n : ℕ) (hn : n*h ≤ 1) :
    ‖f (n*h) - (step H G h)^[n] (f 0)‖ ≤ (K*B+D)*h*(n*h)*exp (K*(n*h)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    rw [Function.iterate_succ_apply']
    have ht : n*h ≤ 1 := by linarith only [hn,hh]
    have h₁ := ih ht
    have h₂ : ‖f (n*h) - (step H G h)^[n] (f 0)‖ ≤ 1 :=
      h₁.trans ((small_bound ha hh ht).trans he)
    have inBall : (step H G h)^[n] (f 0) ∈ closedBall 0 (R+1) := by
      rw [mem_closedBall,dist_zero_right]
      rw [norm_sub_rev] at h₂
      exact (norm_le_norm_sub_add _ _).trans
        ((add_le_add h₂ (hf (n*h) ⟨by positivity,ht⟩)).trans (le_of_eq (add_comm _ _)))
    have inTrue (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : f s ∈ closedBall 0 (R+1) := by
      rw [mem_closedBall,dist_zero_right]
      exact (hf s hs).trans (le_add_of_nonneg_right zero_le_one)
    exact (local_error d hb hk inTrue hg hh (by positivity) hn inBall).trans
      ((add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl).trans
        (increase ha hh (by positivity)))


assert_kernel_only small_bound
assert_kernel_only iterate_bound

end TetraStereo.Engine.RingSaddle.Passage.Shear
end
