import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesWindow

/-! # The first positive turn and exact mechanical energy -/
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

theorem continuous_turn (bd : BddAbove (window V a)) :
    ContinuousOn (ascend V a) (Icc 0 (sSup (window V a))) := by
  intro u hu
  rcases hu.2.eq_or_lt with rfl|lt
  · unfold ContinuousWithinAt
    rw [w.finish bd]
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨x,hx,xl⟩ := exists_between (max_lt hb (neg_lt_self w.pos))
      have bx := (max_lt_iff.mp hx).1
      have ix : x ∈ Ioo (-a) a := ⟨(max_lt_iff.mp hx).2,xl⟩
      have iw : flight V a x ∈ window V a := mem_image_of_mem _ ix
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (w.before bd iw))] with y hy ly
      rcases hy.2.eq_or_lt with rfl|ly'
      · rwa [w.finish bd]
      have l := w.increasing iw (w.inside ⟨hy.1,ly'⟩) ly
      rw [w.left ix] at l
      exact bx.trans l
    intro b hb
    filter_upwards [self_mem_nhdsWithin] with y hy
    rcases hy.2.eq_or_lt with rfl|ly
    · rwa [w.finish bd]
    exact (right (w.inside ⟨hy.1,ly⟩)).1.2.trans hb
  exact (w.derivative (w.inside ⟨hu.1,lt⟩)).continuousAt.continuousWithinAt

theorem quarter (bd : BddAbove (window V a)) :
    Quarter f (ascend V a) (fun t => speed V a (ascend V a t)) (sSup (window V a)) a := by
  have ct : Continuous (speed V a) := by have c := w.work.diff.continuous; unfold speed; fun_prop
  exact ⟨w.before bd w.origin,w.pos,w.start,w.finish bd,by simp [w.finish bd,speed],
    w.continuous_turn bd,ct.comp_continuousOn (w.continuous_turn bd),
    fun _ ht => w.speed_pos (right (w.inside ht)).1,
    fun _ ht => w.derivative (w.inside ht),fun _ ht => w.accel (w.inside ht)⟩

theorem balance (bd : BddAbove (window V a)) (t : ℝ) (ht : t ∈ Icc 0 (sSup (window V a))) :
    (speed V a (ascend V a t))^2/2 + V (ascend V a t) = V a := by
  rcases ht.2.eq_or_lt with rfl|lt
  · simp [w.finish bd,speed]
  rw [speed,sq_sqrt (w.drop (right (w.inside ⟨ht.1,lt⟩)).1).le]
  ring

assert_kernel_only continuous_turn
assert_kernel_only quarter
assert_kernel_only balance
end Well

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
