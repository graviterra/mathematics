import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportQuarter

/-! # Inverting the flight time without an endpoint integral -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory Function
open scoped Topology InnerProductSpace

variable {f V q v : ℝ → ℝ} {h r a b x t T : ℝ}

/-- The flight time is used only in the open region of positive speed.
No integrability at the turn is needed to construct the motion. -/
def speed (V : ℝ → ℝ) (a x : ℝ) := √(2*(V a - V x))
def flight (V : ℝ → ℝ) (a x : ℝ) := ∫ y in (0:ℝ)..x, (speed V a y)⁻¹
def window (V : ℝ → ℝ) (a : ℝ) := flight V a '' Ioo (-a) a

structure Well (f V : ℝ → ℝ) (a : ℝ) : Prop where
  work : Work f V
  ev : ∀ x, V (-x) = V x
  mono : StrictMonoOn V (Ici 0)
  pos : 0 < a

namespace Well
variable (w : Well f V a)
include w

theorem drop (hx : x ∈ Ioo (-a) a) : 0 < 2*(V a - V x) := by
  have e : V |x| = V x := by
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h,w.ev]
    · rw [abs_of_nonneg h]
  have c := w.mono (abs_nonneg x) w.pos.le (abs_lt.mpr hx)
  rw [e] at c
  exact mul_pos two_pos (sub_pos.mpr c)

theorem speed_pos (hx : x ∈ Ioo (-a) a) : 0 < speed V a x := sqrt_pos.mpr (w.drop hx)

theorem dtime (hx : x ∈ Ioo (-a) a) :
    HasDerivAt (flight V a) (speed V a x)⁻¹ x := by
  have ct : Continuous (speed V a) := by have h := w.work.diff.continuous; unfold speed; fun_prop
  have cm : ContinuousOn (fun y => (speed V a y)⁻¹) (Ioo (-a) a) :=
    ct.continuousOn.inv₀ (fun y hy => (w.speed_pos hy).ne')
  have zz : (0:ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr w.pos,w.pos⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((cm.mono (ordConnected_Ioo.uIcc_subset zz hx)).intervalIntegrable)
    ct.measurable.inv.aestronglyMeasurable.stronglyMeasurableAtFilter
    (cm.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem inc : StrictMonoOn (flight V a) (Ioo (-a) a) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (w.dtime hx).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [(w.dtime (interior_subset hy)).deriv]
  exact inv_pos.mpr (w.speed_pos (interior_subset hy))

theorem between {y : ℝ} (hx : x ∈ Ioo (-a) a) (hy : y ∈ Ioo (-a) a)
    (ht : t ∈ Icc (flight V a x) (flight V a y)) : t ∈ window V a := by
  have sub := ordConnected_Ioo.out hx hy
  have le : x ≤ y := (w.inc.le_iff_le hx hy).mp (ht.1.trans ht.2)
  exact image_mono sub (intermediate_value_Icc le (fun z hz =>
    (w.dtime (sub hz)).continuousAt.continuousWithinAt) ht)

theorem opened : IsOpen (window V a) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨l,hl,lx⟩ := exists_between hx.1
  obtain ⟨r,xr,hr⟩ := exists_between hx.2
  have el : l ∈ Ioo (-a) a := ⟨hl,lx.trans hx.2⟩
  have er : r ∈ Ioo (-a) a := ⟨hx.1.trans xr,hr⟩
  exact mem_of_superset (Icc_mem_nhds (w.inc el hx lx) (w.inc hx er xr))
    (fun _ ht => w.between el er ht)

assert_kernel_only drop
assert_kernel_only speed_pos
assert_kernel_only dtime
assert_kernel_only inc
assert_kernel_only between
assert_kernel_only opened
end Well

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
