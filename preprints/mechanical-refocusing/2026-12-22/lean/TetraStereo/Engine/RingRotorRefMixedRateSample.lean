import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateRay

/-! # Actual readings and the linearized trace of a two-mode launch -/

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

open Radial
open scoped Classical

/-- The three indices are the two launch modes a,c and the measured mode b. -/
abbrev Test (κ : Type) := κ × κ × κ

def step (a c : κ) : ℕ := if a = c then 0 else 2

def impulse (v : κ → X) (S C : κ → ℝ → ℝ) (h : ℝ) (b : κ) :=
  (S b h • v b, (-C b h) • v b)

def reading (v : κ → X) (S C : κ → ℝ → ℝ) (h : ℝ) (hc : Complete F)
    (j : ℕ) (q : Test κ) :=
  mixed hc h (v q.1) (v q.2.1) (v q.2.2) (impulse v S C h q.2.2)
    (2*(j+1)) (step q.1 q.2.1)

def amp (j : ℕ) (d : κ → ι → ℝ) (b : κ) (M : ι → ℝ) (i : ι) :=
  coeff j * M i * (2*(j:ℝ)+3) * (d b i)^2

omit [FiniteDimensional ℝ Y] in
theorem trace_pair (ax : Axes J P v w d y) (wave : Waves w S C)
    (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0) (df : fderiv ℝ F 0 = P)
    (a c : κ) (i : ι) (s t : ℝ) :
    J i (ray hc (v a + s • v c) 0 t) =
      (Modal.trace C d a i t + s * Modal.trace C d c i t) • y i := by
  have e : ray hc (v a+s • v c) 0 t = ray hc (v a) 0 t + s • ray hc (v c) 0 t := by
    simp only [ray_zero,← map_smul,← map_add]
    simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [e,map_add,map_smul,ax.modal_trace wave hc af f0 df,ax.modal_trace wave hc af f0 df,
    smul_smul,add_smul]

theorem before_extraction (ax : Axes J P v w d y) (wave : Waves w S C)
    (he : Valid J I e) (hh : H.toLinearMap.IsSymmetric)
    (hp : near I e H = P) (ht : 0 < h) (j : ℕ) (a c b : κ) (s : ℝ) :
    Stability.read (splitField I e H hh).complete h (v a+s • v c) (v b)
        (impulse v S C h b) (2*(j+1)) -
      Stability.read (Stability.complete P J j (data I e j)) h (v a+s • v c) (v b)
        (impulse v S C h b) (2*(j+1)) =
      ∫ t in (0:ℝ)..h, S b (h-t)^2 * ∑ i, amp j d b (fun i => mom I e i j) i *
        (Modal.trace C d a i t + s * Modal.trace C d c i t)^(2*(j+1)) := by
  have A := splitField I e H hh
  have af := mixed_analytic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have D := mixed_cubic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  let M := data I e j
  have B := Stability.complete P J j M
  have ag : AnalyticOnNhd ℝ (aux P J j M) univ :=
    (fixed_parameter (aux_smooth P J j) M).analyticOnNhd
  have g0 : aux P J j M 0 = 0 := by simp [aux,term]
  have df : fderiv ℝ (field I e H) 0 = P := (D.derivative A.regular).trans hp
  have dg : fderiv ℝ (aux P J j M) 0 = P := derivative P J j M
  have ef : fderiv ℝ (field I e H) 0 (v b) = w b • v b := by rw [df,ax.mode]
  have eg : fderiv ℝ (aux P J j M) 0 (v b) = w b • v b := by rw [dg,ax.mode]
  refine (rest_formula A B af ag D.still g0 ht (by omega : 0 < 2*(j+1))
    (smooth_defect J I e H j) (expansion he hp j) (v a+s • v c) (v b) ef eg
    (wave.flow b) (wave.start b) (wave.velocity b)).trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  simp only [top_entry he]
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_axis _ _ (trace_pair ax wave B ag g0 dg a c i s t) (ax.edge b i) (ax.unit i)]
  unfold amp
  ring

assert_kernel_only trace_pair
assert_kernel_only before_extraction
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
