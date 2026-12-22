import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeStep

/-!
# Control by a Lipschitz constant on one compact tube
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Shear

open Set Filter
open scoped Topology


open Metric Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H G : X → X} {f : ℝ → X} {h t R A B : ℝ} {K : NNReal}


theorem local_error {D : ℝ} (d : ∀ t, HasDerivAt f (H (f t)) t)
    (hb : ∀ r ∈ Icc (0:ℝ) 1, ‖H (f r)‖ ≤ B) (hk : LipschitzOnWith K H (closedBall 0 R))
    (hf : ∀ r ∈ Icc (0:ℝ) 1, f r ∈ closedBall 0 R)
    (hg : ∀ x ∈ closedBall (0:X) R, ‖G x‖ ≤ D)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (he : t+h ≤ 1)
    {x : X} (hx : x ∈ closedBall 0 R) :
    ‖f (t+h) - step H G h x‖ ≤
      (1+K*h) * ‖f t-x‖ + (K*B+D)*h^2 := by
  have hk' := hk.dist_le_mul (f t) (hf t ⟨ht,by linarith⟩) x hx
  rw [dist_eq_norm,dist_eq_norm] at hk'
  have h₁ : ‖(f t-x) + h • (H (f t)-H x)‖ ≤ ‖f t-x‖ + h*(K*‖f t-x‖) := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left hk' hh
  have hg' : ‖h^2 • G x‖ ≤ h^2*D := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hg _ hx) (sq_nonneg _)
  rw [show f (t+h) - step H G h x =
      (f (t+h) - (f t + h • H (f t))) +
        ((f t-x) + h • (H (f t)-H x)) - h^2 • G x by rw [step,smul_sub]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (drift d hb hk hf hh ht he) h₁)) hg').trans ?_)
  exact le_of_eq (by ring)

/-- Discrete Grönwall bound, written using physical elapsed time. -/
theorem increase (ha : 0 ≤ A) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    (1+K*h) * (A*h*t*exp (K*t)) + A*h^2 ≤ A*h*(t+h)*exp (K*(t+h)) := by
  have he : (1+K*h) * exp (K*t) ≤ exp (K*(t+h)) := by
    rw [mul_add (K:ℝ),exp_add,mul_comm (exp _),add_comm 1]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le
  have hr := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A*h*t)
  have hg := mul_le_mul_of_nonneg_left
    (Real.one_le_exp (by positivity : 0 ≤ (K:ℝ)*(t+h))) (by positivity : 0 ≤ A*h^2)
  linarith only [hr,hg]


assert_kernel_only local_error
assert_kernel_only increase

end TetraStereo.Engine.RingSaddle.Passage.Shear
end
