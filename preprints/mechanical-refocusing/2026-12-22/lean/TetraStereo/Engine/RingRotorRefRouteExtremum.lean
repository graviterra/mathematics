import TetraStereo.KernelOnly
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TetraStereo.Engine.RingRotorRefRouteStationary

/-!
# Nonzero homogeneous gradient fields have a nonzero stationary direction
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G : X → X} {U V : X → ℝ}
  {hc : Complete F} {hg : Complete G} {h : ℝ} {j m n : ℕ} {x : X}

variable {d : X → X} {u : X → ℝ}

theorem peak (m : ℕ) (hu : Continuous u) (pos : 0 < m)
    (hom : ∀ (s : ℝ) (x : X), u (s • x) = (s^2)^m * u x)
    (y : X) (hy : u y ≠ 0) :
    ∃ x, ‖x‖ = 1 ∧ u x ≠ 0 ∧ ∀ z : X, u y * u z ≤ u y * u x * (‖z‖^2)^m := by
  have hzero : u 0 = 0 := by simpa [zero_pow pos.ne'] using hom 0 0
  have ny : y ≠ 0 := fun h => hy (h ▸ hzero)
  have unit (z : X) (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ Metric.sphere (0:X) 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using norm_smul_inv_norm hz
  obtain ⟨x,hx,hmax⟩ := (isCompact_sphere (0:X) 1).exists_isMaxOn
    ⟨_,unit y ny⟩ (continuous_const.mul hu).continuousOn (f := fun z => u y * u z)
  have b (z : X) : u y * u z ≤ u y * u x * (‖z‖^2)^m := by
    by_cases hz : z = 0
    · simp [hz,hzero,zero_pow pos.ne']
    have a : u y * u (‖z‖⁻¹ • z) ≤ u y * u x := isMaxOn_iff.mp hmax _ (unit z hz)
    rw [hom,inv_pow,inv_pow,← mul_assoc,mul_right_comm,← div_eq_mul_inv] at a
    exact (div_le_iff₀ (by positivity)).mp a
  refine ⟨x,by simpa using hx,?_,b⟩
  intro hz
  have e := b y
  rw [hz,mul_zero,zero_mul] at e
  exact (mul_self_pos.mpr hy).not_ge e

theorem stationary (m : ℕ) (hu : Continuous u) (pos : 0 < m)
    (hom : ∀ (s : ℝ) (x : X), u (s • x) = (s^2)^m * u x)
    (der : ∀ x z, HasDerivAt (fun t : ℝ => u (x+t • z)) (2*m*⟪z,d x⟫_ℝ) 0)
    (ne : ∃ y, d y ≠ 0) : ∃ x, x ≠ 0 ∧ ∃ l : ℝ, l ≠ 0 ∧ d x = l • x := by
  have np : (m:ℝ) ≠ 0 := by positivity
  have hp : ∃ y, u y ≠ 0 := by
    by_contra! hz
    obtain ⟨y,hy⟩ := ne
    have eq : 2*(m:ℝ)*⟪d y,d y⟫_ℝ = 0 := (der y (d y)).unique
      (by simp_rw [hz]; exact hasDerivAt_const _ _)
    exact hy ((inner_self_eq_zero (𝕜 := ℝ)).mp
      ((mul_eq_zero.mp eq).resolve_left (by positivity)))
  obtain ⟨y,hy⟩ := hp
  obtain ⟨x,hx,nx,b⟩ := peak m hu pos hom y hy
  refine ⟨x,fun h => by simp [h] at hx,u x,nx,?_⟩
  apply ext_inner_left ℝ
  intro z
  have a : HasDerivAt (fun t : ℝ => x+t • z) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x
  have e := (((a.inner ℝ a).pow m).const_mul (u y * u x)).sub ((der x z).const_mul (u y))
  have min : IsLocalMin (fun t : ℝ => u y * u x * (⟪x+t • z,x+t • z⟫_ℝ)^m -
      u y * u (x+t • z)) 0 := by
    refine Eventually.of_forall fun t => ?_
    simp only [zero_smul,add_zero,real_inner_self_eq_norm_sq,hx,one_pow,mul_one,sub_self]
    exact sub_nonneg.mpr (b _)
  have hz := min.hasDerivAt_eq_zero e
  simp only [zero_smul,add_zero,real_inner_self_eq_norm_sq,hx,one_pow,mul_one,
    real_inner_comm x z] at hz
  rw [real_inner_smul_right,real_inner_comm x z]
  apply mul_left_cancel₀ (show u y * (2*m) ≠ 0 by exact mul_ne_zero hy (by positivity))
  linarith

assert_kernel_only peak
assert_kernel_only stationary

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
