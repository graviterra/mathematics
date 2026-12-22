import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteSignal

/-!
# Pairs of opposite impulses separate even when the linear response refocuses
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ} 
variable {A T : X →L[ℝ] X} {h s b K σ : ℝ} {p d : X}


variable {w u : ℝ → X}


def arrive (hc : Complete F) (h : ℝ) (x p d : X) (s : ℝ) :=
  (hc.atTime h (x,p+s • d)).1

theorem Offset.launch_bound (o : Offset F A b) (hc : Complete F)
    (mw : Motion A w u) (hw : w 0 = 0) (x p : X) (h : ℝ) :
    ∃ C : ℝ, ∀ s : ℝ, ∀ t ∈ Icc 0 h, ‖arrive hc t x p (u 0) s - s • w t‖ ≤ C := by
  obtain ⟨C,hC⟩ := o.tracks mw hw x p h
  exact ⟨C,fun s => hC s _ _ (hc.run (x,p+s • u 0)) (by rw [arrive,Complete.atTime,hc.start]) (by rw [hc.start])⟩

/-- The same inequality holds for both signs of the launch.
Subtracting endpoints eliminates the unknown common baseline. -/
theorem Detects.opposite (g : Detects F A T σ K) (o : Offset F A b)
    (hc : Complete F) (hf : Continuous F) (hh : 0 ≤ h)
    (mw : Motion A w u) (hw : w 0 = 0) (he : w h = 0) (x p : X) :
    ∃ D : ℝ, ∀ s : ℝ, 2 * |s| * signal T w h ≤
      s*σ * ⟪u h,arrive hc h x p (u 0) (-s) - arrive hc h x p (u 0) s⟫_ℝ + D := by
  obtain ⟨C,hC⟩ := o.launch_bound hc mw hw x p h
  let B := h*(K + ‖T‖*C + |σ| * (C*b))
  have f (s : ℝ) : |s| * signal T w h ≤
      s * σ * (⟪u 0,x⟫_ℝ - ⟪u h,arrive hc h x p (u 0) s⟫_ℝ) + B := by
    have ht := g.signal_bound o hf hh mw hw he (hc.run (x,p+s • u 0)) (hC s)
    rw [hc.start] at ht
    exact ht
  refine ⟨2 * B,fun s => ?_⟩
  have hn := f (-s)
  rw [abs_neg] at hn
  rw [inner_sub_right]
  linarith only [f s,hn]

/-- An explicit eventual lower bound for the measured chord. -/
theorem Detects.resonant_gap (g : Detects F A T σ K) (o : Offset F A b)
    (hc : Complete F) (hf : Continuous F) (hh : 0 < h)
    (mw : Motion A w u) (hw : w 0 = 0) (he : w h = 0)
    (hn : ∃ t ∈ Icc 0 h, T (w t) ≠ 0) (x p : X) :
    ∀ᶠ s in atTop, signal T w h <
      σ * ⟪u h,arrive hc h x p (u 0) (-s) - arrive hc h x p (u 0) s⟫_ℝ := by
  obtain ⟨D,hd⟩ := g.opposite o hc hf hh.le mw hw he x p
  have hp := signal_pos hh mw hn
  filter_upwards [eventually_gt_atTop (D / signal T w h),eventually_gt_atTop (0:ℝ)] with s hs hsp
  have ht := hd s
  rw [abs_of_pos hsp] at ht
  apply lt_of_mul_lt_mul_left _ hsp.le
  linarith only [ht,(div_lt_iff₀ hp).mp hs]

assert_kernel_only Offset.launch_bound
assert_kernel_only Detects.opposite
assert_kernel_only Detects.resonant_gap

end TetraStereo.Engine.RingSaddle.Passage
end
