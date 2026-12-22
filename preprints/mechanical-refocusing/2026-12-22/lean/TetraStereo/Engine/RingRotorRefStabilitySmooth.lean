import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityRead

/-! # Uniform dependence of the measured coefficients on a compact parameter set -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {g : Z → X → X}

theorem analytic_signal {F : X → X} (a : AnalyticOnNhd ℝ F univ) (c : Complete F)
    (h : ℝ) (x z : X) (v : X × X) : AnalyticOnNhd ℝ (signal c h x z v) univ := by
  have f : ContDiff ℝ ω (posMap c h) := (posMap_analytic _ a _).contDiff
  have d : ContDiff ℝ ω (fun s : ℝ => ((s • x, (0:X)))) :=
    (contDiff_id.smul contDiff_const).prodMk contDiff_const
  have df : ContDiff ℝ ω (fderiv ℝ (posMap c h)) := f.fderiv_right (by simp)
  exact ((innerSL ℝ z).contDiff.comp ((df.comp d).clm_apply contDiff_const)).analyticOnNhd

omit [FiniteDimensional ℝ Z] in
theorem partials {f : Z → ℝ → ℝ} (a : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (fun p => iteratedDeriv n (f p))) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have d : ContDiff ℝ ∞ (Function.uncurry (fun p : Z × ℝ => iteratedDeriv n (f p.1))) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    simp only [iteratedDeriv_succ]
    exact d.fderiv_apply contDiff_snd (contDiff_const (c := (1:ℝ))) (by simp)

theorem smooth_read (a : ContDiff ℝ ω (Function.uncurry g)) (c : ∀ z, Complete (g z))
    (h : ℝ) (x z : X) (v : X × X) (n : ℕ) :
    ContDiff ℝ 1 (fun p => read (c p) h x z v n) := by
  have f : ContDiff ℝ ∞ (fun p : Z × X × X => (c p.1).atTime h p.2) :=
    (family a c h).contDiff
  have b : ContDiff ℝ ∞ (Function.uncurry (fun p : Z × ℝ => posMap (c p.1) h)) :=
    (f.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).fst
  have d : ContDiff ℝ ∞ (fun p : Z × ℝ => ((p.2 • x, (0:X)))) :=
    (contDiff_snd.smul contDiff_const).prodMk contDiff_const
  have sg : ContDiff ℝ ∞ (Function.uncurry (fun p => signal (c p) h x z v)) :=
    (innerSL ℝ z).contDiff.comp (b.fderiv_apply d contDiff_const (by simp))
  exact ((((partials sg n).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))).div_const _

theorem lip_read (a : ContDiff ℝ ω (Function.uncurry g)) (c : ∀ z, Complete (g z))
    (h : ℝ) (x z : X) (v : X × X) (n : ℕ) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p q, ‖p‖ ≤ B → ‖q‖ ≤ B →
      |read (c p) h x z v n - read (c q) h x z v n| ≤ K*‖p-q‖ := by
  obtain ⟨K,d⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:Z) B) (smooth_read a c h x z v n).locallyLipschitz.locallyLipschitzOn
  refine ⟨K,K.coe_nonneg,fun p q hp hq => ?_⟩
  simpa only [Real.dist_eq,dist_eq_norm] using d.dist_le_mul p (by simpa using hp) q
    (by simpa using hq)

assert_kernel_only analytic_signal
assert_kernel_only partials
assert_kernel_only smooth_read
assert_kernel_only lip_read
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
