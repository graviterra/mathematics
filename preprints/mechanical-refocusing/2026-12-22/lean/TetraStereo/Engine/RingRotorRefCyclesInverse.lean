import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesFlight

/-! # The scalar ODE on the full image of the open flight interval -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory Function
open scoped Topology InnerProductSpace

variable {f V q v : ℝ → ℝ} {h r a b x t T : ℝ}

open scoped Classical in
def ascend (V : ℝ → ℝ) (a t : ℝ) :=
  if t ∈ window V a then invFunOn (flight V a) (Ioo (-a) a) t else a

theorem right (ht : t ∈ window V a) :
    ascend V a t ∈ Ioo (-a) a ∧ flight V a (ascend V a t) = t := by
  rw [ascend,if_pos ht]
  exact invFunOn_pos ht

theorem zero_time (V : ℝ → ℝ) (a : ℝ) : flight V a 0 = 0 := by simp [flight]

namespace Well
variable (w : Well f V a)
include w

theorem left (hx : x ∈ Ioo (-a) a) : ascend V a (flight V a x) = x :=
  w.inc.injOn (right (mem_image_of_mem _ hx)).1 hx (right (mem_image_of_mem _ hx)).2

theorem start : ascend V a 0 = 0 := by
  simpa only [zero_time] using w.left (show (0:ℝ) ∈ Ioo (-a) a from ⟨neg_lt_zero.mpr w.pos,w.pos⟩)

theorem increasing : StrictMonoOn (ascend V a) (window V a) := by
  intro x hx y hy lt
  rw [← w.inc.lt_iff_lt (right hx).1 (right hy).1,(right hx).2,(right hy).2]
  exact lt

theorem derivative (ht : t ∈ window V a) :
    HasDerivAt (ascend V a) (speed V a (ascend V a t)) t := by
  have c : ContinuousAt (ascend V a) t := by
    apply w.increasing.continuousAt_of_image_mem_nhds (w.opened.mem_nhds ht)
    exact mem_of_superset (isOpen_Ioo.mem_nhds (right ht).1)
      fun y hy => ⟨_,mem_image_of_mem _ hy,w.left hy⟩
  simpa using HasDerivAt.of_local_left_inverse c (w.dtime (right ht).1)
    (inv_ne_zero (w.speed_pos (right ht).1).ne') ((w.opened.eventually_mem ht).mono
      fun _ hu => (right hu).2)

theorem potential (x : ℝ) : HasDerivAt V (-f x) x := by
  have l := (w.work x).hasDerivAt
  change HasDerivAt V ((1:ℝ)*(-f x)) x at l
  simpa using l

theorem accel (ht : t ∈ window V a) :
    HasDerivAt (fun s => speed V a (ascend V a s)) (f (ascend V a t)) t := by
  have s := (w.potential _).comp t (w.derivative ht)
  have l := (((s.const_sub (V a)).const_mul 2).sqrt (w.drop (right ht).1).ne')
  convert l using 1
  have p := w.speed_pos (right ht).1
  unfold speed at p ⊢
  simp only [comp_apply]
  field_simp

assert_kernel_only left
assert_kernel_only start
assert_kernel_only increasing
assert_kernel_only derivative
assert_kernel_only potential
assert_kernel_only accel
end Well
assert_kernel_only ascend
assert_kernel_only right
assert_kernel_only zero_time

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
