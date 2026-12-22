import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalLower

/-! # Two-mode recovery with a quantitative response at every positive duration -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {m : ℕ} {S C R B : ℝ → ℝ} {w l a b Ω : ℝ}
open Real

variable {F G : X → X} {U : X → ℝ} {A T : X →L[ℝ] X} {D : ℝ → X → X}

theorem quantitative (r : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (f0 : F 0 = 0) (g0 : G 0 = 0) (hn : h ≠ 0)
    (hm : Even m) (hp : 0 < m) (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) = s^(m+1) • D s x)
    (dh : ∀ (s : ℝ) x, D 0 (s • x) = s^(m+1) • D 0 x)
    (x z : X) (l w : ℝ) (ex : fderiv ℝ G 0 x = l • x)
    (ef : fderiv ℝ F 0 z = w • z) (eg : fderiv ℝ G 0 z = w • z)
    {S C R B : ℝ → ℝ}
    (a : Motion (fun y => w*y) S C) (S0 : S 0 = 0) (C0 : C 0 = 1)
    (b : Motion (fun y => l*y) R B) (R0 : R 0 = 0) (B0 : B 0 = 1)
    (ho : 0 < Ω) (hw : -Ω^2 ≤ w) (hl : -Ω^2 ≤ l) :
    let v := (S |h| • z,(-C |h|) • z)
    let I := ∫ t in (0:ℝ)..|h|, S (|h|-t)^2 * B t^m
    19 * (min |h| (1/(Ω*√m)))^3 / 480 ≤ I ∧ Tendsto (fun s : ℝ =>
      ⟪z,((s^m)⁻¹ • (fderiv ℝ (posMap r.complete |h|) (s • x,0) -
        fderiv ℝ (posMap hg |h|) (s • x,0))) v⟫_ℝ) (𝓝[≠] 0)
      (𝓝 (I * ⟪z,fderiv ℝ (D 0) x z⟫_ℝ)) := by
  exact ⟨cross_bound (abs_pos.mpr hn) hm hp a S0 C0 b R0 B0 ho hw hl,
    (Radial.cross_limit r hg af ag f0 g0 hn hm hp hd he dh x z l w ex ef eg a S0 C0 b R0 B0).2⟩

assert_kernel_only quantitative
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
