import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteLaunch

/-!
# A refocusing displacement has to engage the linear force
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


/-- The zero linear force cannot refocus a nonzero launch in positive time. -/
theorem no_free_return (hh : 0 < h) (mw : Motion A w u)
    (hw : w 0 = 0) (he : w h = 0) (hn : u 0 ≠ 0) :
    ∃ t ∈ Icc 0 h, A (w t) ≠ 0 := by
  by_contra! h0
  have hb := Flight.ballistic (mw.segment h) (B := 0) le_rfl
    (fun s hs => by rw [h0 s hs,norm_zero]) (right_mem_Icc.mpr hh.le)
  simp [hw,he,hh.ne',hn] at hb

theorem Offset.away (o : Offset F A b) (hc : Complete F) (hh : 0 < h)
    (mw : Motion A w u) (hw : w 0 = 0) (he : w h ≠ 0) (x p : X) (r : ℝ) :
    ∀ᶠ s in atTop, r < ‖arrive hc h x p (u 0) (-s) - arrive hc h x p (u 0) s‖ := by
  obtain ⟨C,hC⟩ := o.launch_bound hc mw hw x p h
  have hn := norm_pos_iff.mpr he
  filter_upwards [eventually_gt_atTop ((r+2*C)/‖w h‖),eventually_gt_atTop (0:ℝ)] with s hs hs'
  let q := arrive hc h x p (u 0)
  have hl : ‖q (-s) - (-s) • w h‖ ≤ C := hC _ _ (right_mem_Icc.mpr hh.le)
  have hr : ‖q s - s • w h‖ ≤ C := hC _ _ (right_mem_Icc.mpr hh.le)
  have hd : ‖(-s) • w h - s • w h‖ ≤ C + (‖q (-s)-q s‖ + C) := by
    rw [norm_sub_rev] at hl
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q (-s)) _).trans
      (add_le_add hl ((norm_sub_le_norm_sub_add_norm_sub _ (q s) _).trans (add_le_add le_rfl hr)))
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith only [hs'] : -s-s < 0)] at hd
  change r < ‖q (-s) - q s‖
  linarith only [hd,(div_lt_iff₀ hn).mp hs,mul_pos hs' hn]

theorem Detects.gap (g : Detects F A T σ K) (o : Offset F A b)
    (hc : Complete F) (hf : Continuous F) (hh : 0 < h)
    (mw : Motion A w u) (hw : w 0 = 0)
    (ha : w h = 0 → ∃ t ∈ Icc 0 h, T (w t) ≠ 0) (x p : X) :
    ∃ ε > (0:ℝ), ∀ᶠ s in atTop, ε < ‖arrive hc h x p (u 0) (-s) - arrive hc h x p (u 0) s‖ := by
  by_cases he : w h = 0
  · let D := |σ| * ‖u h‖ + 1
    have hd : 0 < D := by unfold D; positivity
    refine ⟨_,div_pos (signal_pos hh mw (ha he)) hd,?_⟩
    filter_upwards [g.resonant_gap o hc hf hh mw hw he (ha he) x p] with s hs
    let z := arrive hc h x p (u 0) (-s) - arrive hc h x p (u 0) s
    refine (div_lt_iff₀ hd).mpr (hs.trans_le ?_)
    change σ * ⟪u h,z⟫_ℝ ≤ ‖z‖ * D
    calc
      _ ≤ |σ * ⟪u h,z⟫_ℝ| := le_abs_self _
      _ ≤ |σ| * (‖u h‖ * ‖z‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ ‖z‖ * D := by unfold D; linarith only [norm_nonneg z]
  exact ⟨1,zero_lt_one,o.away hc hh mw hw he x p 1⟩

assert_kernel_only no_free_return
assert_kernel_only Offset.away
assert_kernel_only Detects.gap

end TetraStereo.Engine.RingSaddle.Passage
end
