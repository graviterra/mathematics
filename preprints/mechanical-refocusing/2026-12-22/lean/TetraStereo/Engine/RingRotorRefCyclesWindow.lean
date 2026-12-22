import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesInverse

/-! # A return forces the turning time to be finite -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory Function
open scoped Topology InnerProductSpace

variable {f V q v : ℝ → ℝ} {h r a b x t T : ℝ}

namespace Well
variable (w : Well f V a)
include w

theorem origin : (0:ℝ) ∈ window V a :=
  ⟨0,⟨neg_lt_zero.mpr w.pos,w.pos⟩,zero_time _ _⟩

theorem opposite (ht : t ∈ window V a) : -t ∈ window V a := by
  obtain ⟨x,hx,rfl⟩ := ht
  refine ⟨-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
  have eq := intervalIntegral.integral_comp_neg (fun u => (speed V a u)⁻¹) (a := 0) (b := x)
  simp only [speed,w.ev,neg_zero] at eq
  unfold flight speed
  rw [eq,intervalIntegral.integral_symm]

theorem bounded (hh : 0 < h) (p : ∀ q v, Motion f q v → |q h| = |q 0|) :
    BddAbove (window V a) := by
  by_contra bad
  have all (t : ℝ) : t ∈ window V a := by
    obtain ⟨u,hu,lt⟩ := not_bddAbove_iff.mp bad |t|
    obtain ⟨x,hx,ex⟩ := w.opposite hu
    obtain ⟨y,hy,ey⟩ := hu
    exact w.between hx hy (by rw [ex,ey]; exact ⟨(abs_lt.mp lt).1.le,(abs_lt.mp lt).2.le⟩)
  have m : Motion f (ascend V a) (fun r => speed V a (ascend V a r)) :=
    ⟨fun t => w.derivative (all t),fun t => w.accel (all t)⟩
  have e := p _ _ m
  rw [w.start,abs_zero,abs_eq_zero] at e
  exact hh.ne ((w.increasing).injOn (all 0) (all h) (w.start.trans e.symm))

theorem before (bd : BddAbove (window V a)) (ht : t ∈ window V a) :
    t < sSup (window V a) := by
  obtain ⟨y,hy,l⟩ := ((w.opened.eventually_mem ht).filter_mono nhdsWithin_le_nhds :
    ∀ᶠ x in 𝓝[>] t, x ∈ window V a).and self_mem_nhdsWithin |>.exists
  exact lt_of_lt_of_le l (le_csSup bd hy)

theorem inside (ht : t ∈ Ico 0 (sSup (window V a))) : t ∈ window V a := by
  obtain ⟨_,⟨y,hy,rfl⟩,ly⟩ := exists_lt_of_lt_csSup ⟨_,w.origin⟩ ht.2
  exact w.between (show (0:ℝ) ∈ Ioo (-a) a from ⟨neg_lt_zero.mpr w.pos,w.pos⟩) hy
    (by rw [zero_time]; exact ⟨ht.1,ly.le⟩)

theorem finish (bd : BddAbove (window V a)) : ascend V a (sSup (window V a)) = a := by
  exact if_neg (fun e => (lt_irrefl _ (w.before bd e)))

assert_kernel_only origin
assert_kernel_only opposite
assert_kernel_only bounded
assert_kernel_only before
assert_kernel_only inside
assert_kernel_only finish
end Well

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
