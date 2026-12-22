import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusError
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Strict differentiability of the solution map

We only need the linear variational equation along the chosen orbit.
Its coefficient is evaluated there even when comparing two displaced
trajectories. Compactness of the time interval makes the strict
differentiability estimate uniform in time.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter Asymptotics
open scoped Topology

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {H : Y → Y} {p : Y → ℝ → Y} {A V : ℝ → Y →L[ℝ] Y}
  {x : Y} {ε : ℝ}

theorem residual (hc : Continuous (Function.uncurry p))
    (ha : Continuous A) (hd : ∀ t, HasStrictFDerivAt H (A t) (p x t)) (he : 0 < ε) :
    ∀ᶠ z : Y × Y in 𝓝 (x,x), ∀ t ∈ Icc (0:ℝ) 1,
      ‖H (p z.1 t) - H (p z.2 t) - A t (p z.1 t - p z.2 t)‖ ≤
        ε * ‖p z.1 t - p z.2 t‖ := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro s _
  let q := fun a : (Y × Y) × ℝ => (p a.1.1 a.2,p a.1.2 a.2)
  have hq : Continuous q := (hc.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
    (hc.comp (continuous_fst.snd.prodMk continuous_snd))
  have hs := (hq.tendsto ((x,x),s)).eventually ((hd s).isLittleO.bound (half_pos he))
  have ht : ∀ᶠ a : (Y × Y) × ℝ in 𝓝 ((x,x),s), ‖A s - A a.2‖ < ε/2 := by
    have hh : Continuous (fun a : (Y × Y) × ℝ => ‖A s - A a.2‖) :=
      (continuous_const.sub (ha.comp continuous_snd)).norm
    exact hh.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos he))
  filter_upwards [hs,ht] with a h₁ h₂
  let b := q a
  have h₃ := (A s - A a.2).le_of_opNorm_le h₂.le (b.1-b.2)
  rw [ContinuousLinearMap.sub_apply] at h₃
  have h₄ := dist_triangle (H b.1 - H b.2) (A s (b.1-b.2)) (A a.2 (b.1-b.2))
  simp only [dist_eq_norm] at h₄
  change ‖H b.1 - H b.2 - A s (b.1-b.2)‖ ≤ ε/2 * ‖b.1-b.2‖ at h₁
  change ‖H b.1 - H b.2 - A a.2 (b.1-b.2)‖ ≤ ε * ‖b.1-b.2‖
  linarith only [h₁,h₃,h₄]

theorem unit_derivative (hc : Continuous (Function.uncurry p)) (h₀ : ∀ y, p y 0 = y)
    (hp : ∀ y t, HasDerivAt (p y) (H (p y t)) t)
    (ha : Continuous A) (hd : ∀ t, HasStrictFDerivAt H (A t) (p x t))
    (hi : ∀ u, V 0 u = u) (hv : ∀ u t, HasDerivAt (fun s => V s u) (A t (V t u)) t) :
    HasStrictFDerivAt (fun y => p y 1) (V 1) x := by
  obtain ⟨K,hk⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) ha.continuousOn
  rw [hasStrictFDerivAt_iff_isLittleO,isLittleO_iff]
  intro c hc'
  obtain ⟨η,hη,he,hc''⟩ := tolerance K hc'
  filter_upwards [residual hc ha hd hη] with z hz
  have hD (t : ℝ) := (hp z.1 t).sub (hp z.2 t)
  have h := error hD (hv (z.1-z.2)) (by simp [h₀,hi]) hk hη he hz
  simp only [Pi.sub_apply,h₀] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc'' (norm_nonneg _))

/-- The reparametrization handles both positive and negative times. -/
theorem flow_derivative (hc : Continuous (Function.uncurry p)) (h₀ : ∀ y, p y 0 = y)
    (hp : ∀ y t, HasDerivAt (p y) (H (p y t)) t)
    (ha : Continuous A) (hd : ∀ t, HasStrictFDerivAt H (A t) (p x t))
    (hi : ∀ u, V 0 u = u) (hv : ∀ u t, HasDerivAt (fun s => V s u) (A t (V t u)) t)
    (b : ℝ) : HasStrictFDerivAt (fun y => p y b) (V b) x := by
  have hmul (t : ℝ) : HasDerivAt (fun s => b*s) b t := by
    simpa using (hasDerivAt_id' t).const_mul b
  have h := unit_derivative (H := fun y => b • H y)
    (p := fun y t => p y (b*t)) (V := fun t => V (b*t))
    (A := fun t => b • A (b*t)) (x := x)
    (hc.comp (show Continuous (fun a : Y × ℝ => (a.1,b*a.2)) by fun_prop))
    (fun y => by simp [h₀])
    (fun y t => (hp y _).scomp t (hmul t))
    (continuous_const.smul (ha.comp (continuous_const.mul continuous_id)))
    (fun t => (hd (b*t)).const_smul b) (fun u => by simp [hi])
    (fun u t => (hv u _).scomp t (hmul t))
  simpa only [mul_one] using h

assert_kernel_only residual
assert_kernel_only unit_derivative
assert_kernel_only flow_derivative

end TetraStereo.Engine.RingSaddle.Passage.Census
end
