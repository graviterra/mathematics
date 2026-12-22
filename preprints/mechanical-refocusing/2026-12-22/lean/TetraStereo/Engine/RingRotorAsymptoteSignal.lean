import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptotePair

/-!
# An endpoint bound at exact refocusing times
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


/-- Accumulated response in the observed part of the linear motion. -/
def signal (T : X →L[ℝ] X) (w : ℝ → X) (h : ℝ) := ∫ t in (0:ℝ)..h, ‖T (w t)‖

theorem signal_pos (hh : 0 < h) (mw : Motion A w u)
    (hne : ∃ t ∈ Icc 0 h, T (w t) ≠ 0) : 0 < signal T w h := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (mw.position t).continuousAt
  obtain ⟨t,ht,he⟩ := hne
  exact intervalIntegral.integral_pos hh (T.continuous.comp cw).norm.continuousOn
    (fun _ _ => norm_nonneg _) ⟨t,ht,norm_pos_iff.mpr he⟩

theorem Detects.signal_bound (g : Detects F A T σ K) (o : Offset F A b)
    (hf : Continuous F) (hh : 0 ≤ h)
    (mw : Motion A w u) (hw : w 0 = 0) (he : w h = 0) (m : Motion F q v)
    (hC : ∀ t ∈ Icc 0 h, ‖q t-s • w t‖ ≤ C) :
    |s| * signal T w h ≤
      s * σ * (⟪u 0,q 0⟫_ℝ - ⟪u h,q h⟫_ℝ) + h*(K + ‖T‖*C + |σ| * (C*b)) := by
  let D := K + ‖T‖*C + |σ| * (C*b)
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (mw.position t).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (m.position t).continuousAt
  have cg : Continuous (fun t => ⟪w t,F (q t)-A (q t)⟫_ℝ) :=
    cw.inner ((hf.comp cq).sub (A.continuous.comp cq))
  have ci : Continuous (fun t => |s| * ‖T (w t)‖) :=
    continuous_const.mul (T.continuous.comp cw).norm
  have cj : Continuous (fun t => s * σ * ⟪w t,F (q t)-A (q t)⟫_ℝ) :=
    continuous_const.mul cg
  have ck : Continuous (fun _ : ℝ => D) := continuous_const
  have hi := intervalIntegral.integral_mono_on (μ := volume) hh
    (ci.continuousOn.intervalIntegrable_of_Icc hh)
    ((cj.add ck).continuousOn.intervalIntegrable_of_Icc hh) (fun t ht => g.lower o (hC t ht))
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (cj.continuousOn.intervalIntegrable_of_Icc hh) (ck.continuousOn.intervalIntegrable_of_Icc hh),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    o.balance hf hh mw hw he m] at hi
  exact hi

assert_kernel_only signal_pos
assert_kernel_only Detects.signal_bound

end TetraStereo.Engine.RingSaddle.Passage
end
