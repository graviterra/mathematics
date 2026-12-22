import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusPatch
import TetraStereo.Engine.RingRotorCensusSymplectic

/-!
# Which times admit nonconstant positional invariants on an open patch?

Differentiating the invariance identity in the initial velocity shows
that the position projection must have a singular vertical derivative
wherever the positional function has nonzero derivative. Isolated
conjugate times on each trajectory suffice for countability of the
times admitting any such function, even if its derivative is discontinuous.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {U g : X → ℝ} {F : X → X}
  {z : X × X} {h : ℝ}

def exceptions (hc : Complete F) :=
  patchTimes (fun z t => t ∈ conjugate (jacobian hc z))

theorem countable_exceptions (hc : Complete F) (hd : ContDiff ℝ 1 F) (hu : Work F U) :
    (exceptions hc).Countable :=
  countable_patch fun z => isolated (linearization hc hd z).1 hd hu

theorem regular_surjective {W : ℝ → (X × X) →L[ℝ] (X × X)}
    (hh : h ∉ conjugate W) (x : X) : ∃ u : X, (W h (0,u)).1 = x := by
  let P := ((ContinuousLinearMap.fst ℝ X X).comp
    ((W h).comp (ContinuousLinearMap.inr ℝ X X))).toLinearMap
  have hker (u : X) (hu : P u = 0) : u = 0 := by
    by_contra hn
    apply hh
    refine ⟨‖u‖⁻¹ • u,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    · change P (‖u‖⁻¹ • u) = 0
      rw [map_smul,hu,smul_zero]
  have hi : Function.Injective P := by
    intro a b hab
    apply sub_eq_zero.mp
    exact hker _ (by rw [map_sub,hab,sub_self])
  exact LinearMap.injective_iff_surjective.mp hi x

theorem flat_regular (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hg : Differentiable ℝ g) (hh : h ∉ conjugate (jacobian hc z))
    (he : ∀ᶠ w in 𝓝 z, g (hc.atTime h w).1 = g w.1) :
    fderiv ℝ g z.1 = 0 := by
  have hp := (hg (hc.atTime h z).1).hasFDerivAt.comp z
    ((linearization hc hd z).2 h).hasFDerivAt.fst
  have hf := (hg z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hr : (g ∘ (fun w => (hc.atTime h w).1)) =ᶠ[𝓝 z] (g ∘ Prod.fst) := he
  have heq (w : X × X) :
      fderiv ℝ g (hc.atTime h z).1 (jacobian hc z h w).1 = fderiv ℝ g z.1 w.1 :=
    DFunLike.congr_fun ((hp.congr_of_eventuallyEq hr.symm).unique hf) w
  ext v
  obtain ⟨u,hu⟩ := regular_surjective hh (jacobian hc z h (v,0)).1
  change fderiv ℝ g z.1 (v, (0:X)).1 = 0
  rw [← heq,← hu,heq]
  exact map_zero _

omit [FiniteDimensional ℝ X] in
theorem positional_norm (hg : Differentiable ℝ g) (w : X × X) :
    ‖fderiv ℝ (g ∘ Prod.fst) w‖ = ‖fderiv ℝ g w.1‖ := by
  let f : X × X → ℝ := g ∘ Prod.fst
  have hf (v : X × X) : fderiv ℝ f w v = fderiv ℝ g w.1 v.1 := by
    rw [show fderiv ℝ f w = _ from ((hg w.1).hasFDerivAt.comp w hasFDerivAt_fst).fderiv]
    rfl
  change ‖fderiv ℝ f w‖ = _
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [hf]
    exact ((fderiv ℝ g w.1).le_opNorm v.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ f w))
    intro v
    have hh := (fderiv ℝ f w).le_opNorm (v,0)
    simpa [hf,Prod.norm_def] using hh

omit [FiniteDimensional ℝ X] in
theorem bound_position (hc : Complete F) (hg : Differentiable ℝ g)
    (hh : h ∉ exceptions hc) {C : ℝ} (hp : 0 ≤ C)
    (he : ∀ᶠ w in 𝓝 z, h ∉ conjugate (jacobian hc w) → ‖fderiv ℝ g w.1‖ ≤ C) :
    ‖fderiv ℝ g z.1‖ ≤ C := by
  rw [← positional_norm hg z]
  apply bound_patch hh (hg.comp differentiable_fst) hp
  filter_upwards [he] with w hw
  rw [positional_norm hg]
  exact hw

theorem flat_patch (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hg : Differentiable ℝ g) (hh : h ∉ exceptions hc)
    (he : ∀ᶠ w in 𝓝 z, g (hc.atTime h w).1 = g w.1) :
    fderiv ℝ g z.1 = 0 := by
  apply norm_le_zero_iff.mp
  apply bound_position hc hg hh le_rfl
  filter_upwards [he.eventually_nhds] with w hw
  intro ha
  rw [flat_regular hc hd hg ha hw,norm_zero]

assert_kernel_only countable_exceptions
assert_kernel_only regular_surjective
assert_kernel_only flat_regular
assert_kernel_only positional_norm
assert_kernel_only bound_position
assert_kernel_only flat_patch

end TetraStereo.Engine.RingSaddle.Passage.Census
end
