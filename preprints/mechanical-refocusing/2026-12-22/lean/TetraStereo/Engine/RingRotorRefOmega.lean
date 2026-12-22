import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefForm
import TetraStereo.Engine.RingRotorRefPositionData
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Orders of agreement for the canonical form recovered from position

Both position jets are tested against the same generator and variations.
The highest derivative in each expression acts on the generator itself.
At a stationary launch this supplies one additional power of the ray parameter.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Filter
open scoped Topology InnerProductSpace ContDiff PositionCLM

section Estimates

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  {f f' g g' : ℝ → E} {A A' : ℝ → E →L[ℝ] Y}

private structure JetError (n : ℕ) (f g : ℝ → E) : Prop where
  left : ContinuousAt f 0
  right : ContinuousAt g 0
  decay : Tendsto (fun s : ℝ => (s ^ n)⁻¹ • (f s - g s)) (𝓝[≠] 0) (𝓝 0)

private theorem JetError.add (h : JetError n f f') (k : JetError n g g') :
    JetError n (fun s => f s + g s) (fun s => f' s + g' s) := by
  refine ⟨h.left.add k.left, h.right.add k.right, ?_⟩
  simpa only [add_sub_add_comm, smul_add, zero_add] using h.decay.add k.decay

private theorem JetError.sub (h : JetError n f f') (k : JetError n g g') :
    JetError n (fun s => f s - g s) (fun s => f' s - g' s) := by
  refine ⟨h.left.sub k.left, h.right.sub k.right, ?_⟩
  have ht := h.decay.sub k.decay
  rw [sub_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [← smul_sub, sub_sub_sub_comm]

private theorem JetError.lower (h : JetError (n + 1) f f') : JetError n f f' := by
  refine ⟨h.left, h.right, ?_⟩
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := hs.smul h.decay
  rw [zero_smul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [smul_smul, pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (show s ≠ 0 from hs),
    one_mul]

private theorem JetError.app (h : JetError n A A') (hf : ContinuousAt f 0) :
    JetError n (fun s => A s (f s)) (fun s => A' s (f s)) := by
  refine ⟨h.left.clm_apply hf, h.right.clm_apply hf, ?_⟩
  have he : Continuous (fun p : (E →L[ℝ] Y) × E => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  simpa only [Function.comp_def, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply] using
    (he.tendsto _).comp (h.decay.prodMk_nhds (hf.tendsto.mono_left nhdsWithin_le_nhds))

private theorem JetError.atConst (h : JetError n A A') (x : E) :
    JetError n (fun s => A s x) (fun s => A' s x) :=
  h.app continuousAt_const

private theorem JetError.stationary (h : JetError n A A')
    (hf : DifferentiableAt ℝ f 0) (h₀ : f 0 = 0) :
    JetError (n + 1) (fun s => A s (f s)) (fun s => A' s (f s)) := by
  refine ⟨h.left.clm_apply hf.continuousAt, h.right.clm_apply hf.continuousAt, ?_⟩
  have hs : Tendsto (fun s : ℝ => s⁻¹ • f s) (𝓝[≠] 0) (𝓝 (deriv f 0)) := by
    simpa only [zero_add, h₀, sub_zero] using hf.hasDerivAt.tendsto_slope_zero
  have he : Continuous (fun p : (E →L[ℝ] Y) × E => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  simpa only [Function.comp_def, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    map_smul, smul_smul, pow_succ, mul_inv_rev, ContinuousLinearMap.zero_apply] using
    (he.tendsto _).comp (h.decay.prodMk_nhds hs)

end Estimates

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}
  {J J' : ℝ → (X × X →L[ℝ] X)}
  {B B' : ℝ → (X × X →L[ℝ] X × X →L[ℝ] X)}
  {C C' : ℝ → (X × X →L[ℝ] X × X →L[ℝ] X × X →L[ℝ] X)}
  {ξ α β : ℝ → X × X}

private theorem JetError.inner {f f' g g' : ℝ → X}
    (h : JetError n f f') (k : JetError n g g') :
    JetError n (fun s => ⟪f s, g s⟫_ℝ) (fun s => ⟪f' s, g' s⟫_ℝ) := by
  refine ⟨h.left.inner k.left, h.right.inner k.right, ?_⟩
  have hl := h.decay.inner (𝕜 := ℝ) (k.left.tendsto.mono_left nhdsWithin_le_nhds)
  have hr := (h.right.tendsto.mono_left nhdsWithin_le_nhds).inner (𝕜 := ℝ) k.decay
  simpa only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    ← mul_add, sub_add_sub_cancel, inner_zero_left, inner_zero_right, zero_add, smul_eq_mul]
    using hl.add hr

private theorem JetError.velocity (j : JetError (n + 1) J J') (b : JetError n B B')
    (hξ : DifferentiableAt ℝ ξ 0) (hξ₀ : ξ 0 = 0) (hα : ContinuousAt α 0) (u : X × X) :
    JetError (n + 1) (fun s => jetN (J s) (B s) (ξ s) (α s) u)
      (fun s => jetN (J' s) (B' s) (ξ s) (α s) u) :=
  ((b.atConst u).stationary hξ hξ₀).add (j.app hα)

private theorem JetError.mixed (b : JetError (n + 1) B B') (c : JetError n C C')
    (hξ : DifferentiableAt ℝ ξ 0) (hξ₀ : ξ 0 = 0) (hα : ContinuousAt α 0)
    (hβ : ContinuousAt β 0) (u v : X × X) :
    JetError (n + 1) (fun s => jetT (B s) (C s) (ξ s) (α s) (β s) u v)
      (fun s => jetT (B' s) (C' s) (ξ s) (α s) (β s) u v) :=
  ((((c.atConst v).atConst u).stationary hξ hξ₀).add ((b.atConst u).app hβ)).add
    ((b.atConst v).app hα)

/-- Comparing the two position jets at a stationary launch loses only one
order in the pullback of the canonical form. -/
theorem jetOmega_transfer (hJ : ContinuousAt J 0) (hJ' : ContinuousAt J' 0)
    (hB : ContinuousAt B 0) (hB' : ContinuousAt B' 0)
    (hξ : DifferentiableAt ℝ ξ 0) (hξ₀ : ξ 0 = 0) (hα : ContinuousAt α 0)
    (hβ : ContinuousAt β 0)
    (dJ : Tendsto (fun s : ℝ => (s ^ (n + 1))⁻¹ • (J s - J' s)) (𝓝[≠] 0) (𝓝 0))
    (dB : Tendsto (fun s : ℝ => (s ^ n)⁻¹ • (B s - B' s)) (𝓝[≠] 0) (𝓝 0))
    (u v : X × X) :
    Tendsto (fun s : ℝ => (s ^ (n + 1))⁻¹ *
      (jetOmega (J s) (B s) (ξ s) (α s) (β s) u v -
       jetOmega (J' s) (B' s) (ξ s) (α s) (β s) u v)) (𝓝[≠] 0) (𝓝 0) := by
  have j : JetError (n + 1) J J' := ⟨hJ, hJ', dJ⟩
  have b : JetError n B B' := ⟨hB, hB', dB⟩
  have p := (j.atConst u).inner (j.velocity b hξ hξ₀ hβ v)
  have q := (j.atConst v).inner (j.velocity b hξ hξ₀ hα u)
  exact (p.sub q).decay

/-- The corresponding vertical derivative loses two orders. -/
theorem jetDOmega_transfer (hJ : ContinuousAt J 0) (hJ' : ContinuousAt J' 0)
    (hB : ContinuousAt B 0) (hB' : ContinuousAt B' 0)
    (hC : ContinuousAt C 0) (hC' : ContinuousAt C' 0)
    (hξ : DifferentiableAt ℝ ξ 0) (hξ₀ : ξ 0 = 0) (hα : ContinuousAt α 0)
    (hβ : ContinuousAt β 0)
    (dJ : Tendsto (fun s : ℝ => (s ^ (n + 2))⁻¹ • (J s - J' s)) (𝓝[≠] 0) (𝓝 0))
    (dB : Tendsto (fun s : ℝ => (s ^ (n + 1))⁻¹ • (B s - B' s)) (𝓝[≠] 0) (𝓝 0))
    (dC : Tendsto (fun s : ℝ => (s ^ n)⁻¹ • (C s - C' s)) (𝓝[≠] 0) (𝓝 0))
    (u v : X × X) :
    Tendsto (fun s : ℝ => (s ^ (n + 1))⁻¹ *
      (jetDOmega (J s) (B s) (C s) (ξ s) (α s) (β s) u v -
       jetDOmega (J' s) (B' s) (C' s) (ξ s) (α s) (β s) u v)) (𝓝[≠] 0) (𝓝 0) := by
  have j : JetError (n + 2) J J' := ⟨hJ, hJ', dJ⟩
  have b : JetError (n + 1) B B' := ⟨hB, hB', dB⟩
  have c : JetError n C C' := ⟨hC, hC', dC⟩
  have p := ((b.atConst v).atConst u).inner (j.velocity b hξ hξ₀ hβ v).lower
  have q := (j.lower.atConst u).inner (b.mixed c hξ hξ₀ hβ hβ v v)
  have r := ((b.atConst v).atConst v).inner (j.velocity b hξ hξ₀ hα u).lower
  have t := (j.lower.atConst v).inner (b.mixed c hξ hξ₀ hα hβ u v)
  exact (((p.add q).sub r).sub t).decay

private theorem AtRest.error {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : X × X → Y} (e : AtRest n f g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : X) : JetError n (fun s => f (s • x, 0)) (fun s => g (s • x, 0)) := by
  have hs : ContinuousAt (fun s : ℝ => (s • x, (0 : X))) 0 := by fun_prop
  exact ⟨hf.continuous.continuousAt.comp hs, hg.continuous.continuousAt.comp hs, e.ray hf hg x⟩

variable {Q R : X × X → X}

/-- The first two strips of rest data suffice for order six in the form. -/
theorem SamePositions.jetOmega (e : SamePositions Q R)
    (hf : ContDiff ℝ ∞ Q) (hg : ContDiff ℝ ∞ R)
    (hξ : DifferentiableAt ℝ ξ 0) (hξ₀ : ξ 0 = 0)
    (hα : ContinuousAt α 0) (hβ : ContinuousAt β 0) (x : X) (u v : X × X) :
    Tendsto (fun s : ℝ => (s ^ 6)⁻¹ *
      (jetOmega (fderiv ℝ Q (s • x, 0)) (fderiv ℝ (fderiv ℝ Q) (s • x, 0))
         (ξ s) (α s) (β s) u v -
       jetOmega (fderiv ℝ R (s • x, 0)) (fderiv ℝ (fderiv ℝ R) (s • x, 0))
         (ξ s) (α s) (β s) u v)) (𝓝[≠] 0) (𝓝 0) := by
  have hf₁ := (contDiff_infty_iff_fderiv.mp hf).2
  have hg₁ := (contDiff_infty_iff_fderiv.mp hg).2
  have j := e.2.1.error hf₁ hg₁ x
  have b := e.2.2.1.error (contDiff_infty_iff_fderiv.mp hf₁).2
    (contDiff_infty_iff_fderiv.mp hg₁).2 x
  exact jetOmega_transfer (n := 5) j.left j.right b.left b.right hξ hξ₀ hα hβ
    j.decay b.decay u v

/-- Adding the third strip gives order five in the vertical derivative. -/
theorem SamePositions.jetDOmega (e : SamePositions Q R)
    (hf : ContDiff ℝ ∞ Q) (hg : ContDiff ℝ ∞ R)
    (hξ : DifferentiableAt ℝ ξ 0) (hξ₀ : ξ 0 = 0)
    (hα : ContinuousAt α 0) (hβ : ContinuousAt β 0) (x : X) (u v : X × X) :
    Tendsto (fun s : ℝ => (s ^ 5)⁻¹ *
      (jetDOmega (fderiv ℝ Q (s • x, 0)) (fderiv ℝ (fderiv ℝ Q) (s • x, 0))
         (fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) (s • x, 0)) (ξ s) (α s) (β s) u v -
       jetDOmega (fderiv ℝ R (s • x, 0)) (fderiv ℝ (fderiv ℝ R) (s • x, 0))
         (fderiv ℝ (fderiv ℝ (fderiv ℝ R)) (s • x, 0)) (ξ s) (α s) (β s) u v))
      (𝓝[≠] 0) (𝓝 0) := by
  have hf₁ := (contDiff_infty_iff_fderiv.mp hf).2
  have hg₁ := (contDiff_infty_iff_fderiv.mp hg).2
  have hf₂ := (contDiff_infty_iff_fderiv.mp hf₁).2
  have hg₂ := (contDiff_infty_iff_fderiv.mp hg₁).2
  have j := e.2.1.error hf₁ hg₁ x
  have b := e.2.2.1.error hf₂ hg₂ x
  have c := e.2.2.2.error (contDiff_infty_iff_fderiv.mp hf₂).2
    (contDiff_infty_iff_fderiv.mp hg₂).2 x
  exact jetDOmega_transfer (n := 4) j.left j.right b.left b.right c.left c.right
    hξ hξ₀ hα hβ j.decay b.decay c.decay u v

assert_kernel_only jetOmega_transfer
assert_kernel_only jetDOmega_transfer
assert_kernel_only SamePositions.jetOmega
assert_kernel_only SamePositions.jetDOmega

end TetraStereo.Engine.RingSaddle.Passage
end
