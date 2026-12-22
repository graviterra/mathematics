import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesTurn

/-! # The flight integral equals the first turning time -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory Function
open scoped Topology InnerProductSpace

variable {f V q v : ℝ → ℝ} {h r a b x t T : ℝ}

theorem Well.endtime (w : Well f V a) (bd : BddAbove (window V a))
    (hi : IntervalIntegrable (fun x => (speed V a x)⁻¹) volume 0 a) :
    flight V a a = sSup (window V a) := by
  let T := sSup (window V a)
  have pos := w.before bd w.origin
  have maps : MapsTo (ascend V a) (Icc 0 T) (Icc 0 a) := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl|lt
    · rw [w.finish bd]; exact right_mem_Icc.mpr w.pos.le
    have x := w.inside ⟨hu.1,lt⟩
    have le := w.increasing.monotoneOn w.origin x hu.1
    rw [w.start] at le
    exact ⟨le,(right x).1.2.le⟩
  have cf : ContinuousOn (flight V a) (Icc 0 a) := by
    rw [← uIcc_of_le w.pos.le]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have eq : EqOn (flight V a ∘ ascend V a) id (Ico 0 T) :=
    fun _ ht => (right (w.inside ht)).2
  have e := eq.of_subset_closure (cf.comp (w.continuous_turn bd) maps) continuousOn_id
    Ico_subset_Icc_self (by dsimp [T]; rw [closure_Ico pos.ne]) (right_mem_Icc.mpr pos.le)
  simpa only [comp_apply,w.finish bd,id_eq] using e

assert_kernel_only Well.endtime

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
