import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusTangent
import Mathlib.Topology.DiscreteSubset

/-!
# Isolated conjugate times

A nonzero vertical variation can next become vertical only at isolated
times, even if the direction varies with the time. The decisive identity
is orthogonality at a crossing. Taking a limit of difference quotients
would make the velocity of a limiting unit variation orthogonal to itself.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter Endpoint Metric
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U : X → ℝ} {F : X → X} {p : ℝ → X × X}
  {W : ℝ → (X × X) →L[ℝ] (X × X)}

/-- Times when a vertical initial perturbation has zero position
component again. Time zero itself is permitted. -/
def conjugate (W : ℝ → (X × X) →L[ℝ] (X × X)) :=
  {t : ℝ | ∃ u : X, ‖u‖ = 1 ∧ (W t (0,u)).1 = 0}

theorem vertical_test (h : Tangent (coefficient F p) W)
    (hd : ContDiff ℝ 1 F) (hu : Work F U) {t : ℝ} {u : X}
    (hz : (W t (0,u)).1 = 0) (v : X) :
    ⟪(W t (0,v)).1,(W t (0,u)).2⟫_ℝ = 0 := by
  simpa [omega,hz] using h.form hd hu t (0,v) (0,u)

theorem vertical_killed (h : Tangent (coefficient F p) W)
    (hd : ContDiff ℝ 1 F) (hu : Work F U) {t : ℝ} {u : X}
    (hz : (W t (0,u)).1 = 0) (hv : (W t (0,u)).2 = 0) : u = 0 := by
  have he := h.form hd hu t (u,0) (0,u)
  simpa [omega,hz,hv] using he.symm

/-- A converging sequence of unit vertical variations at distinct
nearby crossing times is impossible. -/
theorem crossing_limit (h : Tangent (coefficient F p) W)
    (hd : ContDiff ℝ 1 F) (hu : Work F U) {t : ℝ} {u : X}
    {s : ℕ → ℝ} {v : ℕ → X} (hs : Tendsto s atTop (𝓝[≠] t))
    (hv : Tendsto v atTop (𝓝 u)) (he : ∀ n, (W (s n) (0,v n)).1 = 0) : u = 0 := by
  let e := fun a : ((X × X) →L[ℝ] (X × X)) × X => (a.1 (0,a.2)).1
  have hc : Continuous e := (continuous_fst.clm_apply
    (continuous_const.prodMk continuous_snd)).fst
  have hz : (W t (0,u)).1 = 0 := by
    have hw := ((h.variation t).continuousAt.tendsto.comp
      (hs.mono_right nhdsWithin_le_nhds)).prodMk_nhds hv
    exact tendsto_nhds_unique_of_frequently_eq ((hc.tendsto _).comp hw)
      tendsto_const_nhds (Frequently.of_forall he)
  apply vertical_killed h hd hu hz
  have hl := ((h.variation t).tendsto_slope.comp hs).prodMk_nhds hv
  have ha := ((hc.tendsto _).comp hl)
  change Tendsto (fun n => (slope W t (s n) (0,v n)).1) atTop
    (𝓝 ((coefficient F p t) (W t (0,u))).1) at ha
  rw [coefficient,linear_field hd] at ha
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  refine tendsto_nhds_unique_of_frequently_eq (ha.inner tendsto_const_nhds)
    tendsto_const_nhds (Frequently.of_forall fun n => ?_)
  change ⟪(slope W t (s n) (0,v n)).1,(W t (0,u)).2⟫_ℝ = 0
  simp only [slope_def_module,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    Prod.smul_fst,Prod.fst_sub,he,zero_sub,real_inner_smul_left,inner_neg_left,
    vertical_test h hd hu hz,neg_zero,mul_zero]

theorem isolated [FiniteDimensional ℝ X] (h : Tangent (coefficient F p) W)
    (hd : ContDiff ℝ 1 F) (hu : Work F U) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, s ∉ conjugate W := by
  by_contra hn
  have hf : ∃ᶠ s in 𝓝[≠] t, s ∈ conjugate W := hn
  obtain ⟨s,hs,he⟩ := exists_seq_forall_of_frequently hf
  choose v hv hq using he
  have hv' (n : ℕ) : v n ∈ sphere (0:X) 1 := by simpa [mem_sphere] using hv n
  obtain ⟨u,hu',φ,hφ,hl⟩ := (isCompact_sphere (0:X) 1).tendsto_subseq hv'
  have hz := crossing_limit h hd hu (hs.comp hφ.tendsto_atTop) hl (fun n => hq (φ n))
  simp [hz] at hu'

theorem closed_discrete [FiniteDimensional ℝ X] (h : Tangent (coefficient F p) W)
    (hd : ContDiff ℝ 1 F) (hu : Work F U) :
    IsClosed (conjugate W) ∧ IsDiscrete (conjugate W) :=
  isClosed_and_discrete_iff.mpr fun t => disjoint_principal_right.mpr (isolated h hd hu t)

assert_kernel_only vertical_test
assert_kernel_only vertical_killed
assert_kernel_only crossing_limit
assert_kernel_only isolated
assert_kernel_only closed_discrete

end TetraStereo.Engine.RingSaddle.Passage.Census
end
