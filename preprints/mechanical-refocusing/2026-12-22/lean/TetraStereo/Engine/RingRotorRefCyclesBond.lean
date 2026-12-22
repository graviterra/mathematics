import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesLift

/-! # Realization by an actual smoothed bond -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Cycles

open Set Real Filter Endpoint Refocus
open scoped Topology InnerProductSpace

variable {f : ℝ → ℝ} {q v : ℝ → ℝ} {a b c t k : ℝ}
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {d : X} {Q V : ℝ → X}

/-- Equal unit masses, internal axis d, unit stiffness and smoothing, rest 1/2. -/
def pair (d : X) : Bond X ℝ :=
  ⟨√2 • innerSL ℝ d,1,1/2,1,by norm_num,by norm_num,by norm_num⟩

def scalar (x : ℝ) := -2*x + x/√(1 + 2*x^2)

theorem pair_force (d : X) : (pair d).force = axial d scalar := by
  funext x
  have e : (pair d).r x = √(1 + 2 * ⟪d,x⟫_ℝ^2) := by
    simp only [Bond.r,pair,ContinuousLinearMap.smul_apply,innerSL_apply_apply,smul_eq_mul,
      Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring_nf
  apply ext_inner_right ℝ
  intro y
  unfold Bond.force Bond.linear
  rw [e]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,inner_add_left,
    real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,axial,pair,scalar,
    innerSL_apply_apply,smul_eq_mul,show ∀ a b : ℝ, ⟪a,b⟫_ℝ = b*a from fun _ _ => rfl]
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem scalar_bounds : Bounds scalar := by
  intro x
  have hp : 1 ≤ √(1+2*x^2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  refine ⟨2-1/√(1+2*x^2),⟨?_,?_⟩,by unfold scalar; ring⟩
  · linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hp]
  · exact sub_le_self _ (by positivity)

theorem scalar_smooth : ContDiff ℝ 1 scalar := by
  have e : ContDiff ℝ 1 (fun x : ℝ => √(1+2*x^2)) :=
    (show ContDiff ℝ 1 (fun x : ℝ => 1 + 2*x^2) by fun_prop).sqrt (fun x => by positivity)
  exact (contDiff_const.mul contDiff_id).add (contDiff_id.div e (fun x => by positivity))

theorem scalar_odd (x : ℝ) : scalar (-x) = -scalar x := by
  unfold scalar
  rw [neg_sq]
  ring

assert_kernel_only pair_force
assert_kernel_only scalar_bounds
assert_kernel_only scalar_smooth
assert_kernel_only scalar_odd
end TetraStereo.Engine.RingSaddle.Passage.Cycles
end
