import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityRate

/-! # Even two-mode measurements and their compact parameter bounds -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate

open Set Filter Asymptotics Endpoint Refocus Modal Stability
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {κ : Type} {v : κ → X} {w : κ → ℝ} {d : κ → ι → ℝ}
    {y : ι → Y} {S C : κ → ℝ → ℝ} {F G : X → X} {j l : ℕ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {g : Z → X → X}

def extract (l : ℕ) (f : ℝ → ℝ) := iteratedDeriv l f 0 / l.factorial

/-- First take the homogeneous degree n reading on x+s·y. Its s^l term
is the coefficient of u^(n-l) v^l in the actual reading on u·x+v·y. -/
def mixed (c : Complete F) (h : ℝ) (x y z : X) (V : X × X) (n l : ℕ) :=
  extract l (fun s => Stability.read c h (x+s • y) z V n)

theorem smooth_sample (a : ContDiff ℝ ω (Function.uncurry g)) (c : ∀ z, Complete (g z))
    (h : ℝ) (x y z : X) (V : X × X) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Z × ℝ => Stability.read (c p.1) h (x+p.2 • y) z V n) := by
  have f : ContDiff ℝ ∞ (fun p : Z × X × X => (c p.1).atTime h p.2) :=
    (family a c h).contDiff
  have b : ContDiff ℝ ∞ (Function.uncurry (fun p : (Z × ℝ) × ℝ => posMap (c p.1.1) h)) :=
    (f.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)).fst
  have d : ContDiff ℝ ∞ (fun p : (Z × ℝ) × ℝ => ((p.2 • (x+p.1.2 • y), (0:X)))) :=
    (contDiff_snd.smul (contDiff_const.add
      ((contDiff_snd.comp contDiff_fst).smul contDiff_const))).prodMk contDiff_const
  have sg : ContDiff ℝ ∞ (Function.uncurry
      (fun p : Z × ℝ => Stability.signal (c p.1) h (x+p.2 • y) z V)) :=
    (innerSL ℝ z).contDiff.comp (b.fderiv_apply d contDiff_const (by simp))
  exact ((partials sg n).comp (contDiff_id.prodMk contDiff_const)).div_const _

theorem smooth_line (a : AnalyticOnNhd ℝ F univ) (c : Complete F)
    (h : ℝ) (x y z : X) (V : X × X) (n : ℕ) :
    ContDiff ℝ ∞ (fun s : ℝ => Stability.read c h (x+s • y) z V n) := by
  have d : ContDiff ℝ ω (Function.uncurry (fun _ : ℝ => F)) := a.contDiff.comp contDiff_snd
  exact (smooth_sample d (fun _ => c) h x y z V n).comp
    ((contDiff_const (c := (0:ℝ))).prodMk contDiff_id)

theorem lip_mixed (a : ContDiff ℝ ω (Function.uncurry g)) (c : ∀ z, Complete (g z))
    (h : ℝ) (x y z : X) (V : X × X) (n l : ℕ) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p q, ‖p‖ ≤ B → ‖q‖ ≤ B →
      |mixed (c p) h x y z V n l - mixed (c q) h x y z V n l| ≤ K*‖p-q‖ := by
  have sm : ContDiff ℝ ∞ (Function.uncurry
      (fun p s => Stability.read (c p) h (x+s • y) z V n)) :=
    smooth_sample a c h x y z V n
  have s : ContDiff ℝ 1 (fun p => mixed (c p) h x y z V n l) :=
    (((partials sm l).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)).div_const _
  obtain ⟨K,d⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:Z) B) s.locallyLipschitz.locallyLipschitzOn
  refine ⟨K,K.coe_nonneg,fun p q hp hq => ?_⟩
  simpa only [Real.dist_eq,dist_eq_norm] using d.dist_le_mul p (by simpa using hp) q
    (by simpa using hq)

assert_kernel_only smooth_sample
assert_kernel_only smooth_line
assert_kernel_only lip_mixed
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
