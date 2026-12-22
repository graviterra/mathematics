import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesEnd
import TetraStereo.Engine.RingRotorRefStabilityAbel
import TetraStereo.Engine.RingRotorRefSupportGrid

/-! # Even scalar rigidity from a modulus return of every entire motion -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory Function
open scoped Topology InnerProductSpace

variable {f V q v : ℝ → ℝ} {h r a b x t T : ℝ}

/-- One return on every whole solution suffices. No continuity of the
force and no uniqueness of the initial value problem are assumed. -/
theorem harmonic (work : Work f V) (v0 : V 0 = 0) (ev : ∀ x, V (-x) = V x)
    (mono : StrictMonoOn V (Ici 0)) (hh : 0 < h)
    (p : ∀ q v, Motion f q v → |q h| = |q 0|) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, V x = (n*π/h)^2*x^2/2 := by
  have w : Well f V 1 := ⟨work,ev,mono,one_pos⟩
  have odd (x : ℝ) : f (-x) = -f x := by
    have e := (w.potential (-x)).comp x (hasDerivAt_id' x).neg
    have d : HasDerivAt V (-f (-x) * -1) x := by
      simpa only [Function.comp_def,ev] using e
    simpa using d.unique (w.potential x)
  have key (a : ℝ) (ha : 0 < a) :
      0 < -f a ∧ ∃ n : ℕ, 0 < n ∧ flight V a a = h/(2*n) := by
    have u : Well f V a := ⟨work,ev,mono,ha⟩
    have bd := u.bounded hh p
    obtain ⟨ne,n,hn,eq⟩ := (u.quarter bd).grid work odd (u.balance bd) hh p
    have sign : 0 ≤ derivWithin V (Ici 0) a := mono.monotoneOn.derivWithin_nonneg
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ha),(u.potential a).deriv] at sign
    have pos := sign.lt_of_ne (Ne.symm (neg_ne_zero.mpr ne))
    exact ⟨pos,n,hn,(u.endtime bd (quarter_integrable work.diff.continuous mono ha rfl
      (u.potential a) pos)).trans eq⟩
  exact rigidity_of_grid work.diff.continuous v0 ev mono
    (fun a ha => ⟨_,(key a ha).1,w.potential a⟩) hh (fun a ha => (key a ha).2)

assert_kernel_only harmonic

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
