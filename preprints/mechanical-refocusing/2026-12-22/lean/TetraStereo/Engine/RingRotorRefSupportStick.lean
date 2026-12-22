import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportArc

/-!
# A flat turning point permits a trajectory that sticks
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff



variable {f V q v : ℝ → ℝ} {T a h t x : ℝ}

theorem Arc.odd_extension (m : Arc f q v (Ici 0)) (odd : ∀ x, f (-x) = -f x)
    (z : q 0 = 0) : ∃ Q R, Motion f Q R ∧ EqOn Q q (Ici 0) := by
  let Q := fun t => if 0 ≤ t then q t else -q (0-t)
  let R := fun t => if 0 ≤ t then v t else -(-v (0-t))
  have e : EqOn Q q (Ici 0) := fun _ ht => if_pos ht
  have a : Arc f Q R (Ici 0) := m.congr e (fun _ ht => if_pos ht)
  have b : Arc f Q R (Iic 0) := by
    have mp : MapsTo (fun t : ℝ => 0-t) (Iic 0) (Ici 0) :=
      fun _ ht => mem_Ici.mpr (sub_nonneg.mpr (mem_Iic.mp ht))
    apply ((m.reverse 0 mp).neg odd).congr
    · intro t ht
      rcases (show t ≤ 0 from ht).eq_or_lt with rfl|h
      · simp [Q,z]
      exact if_neg h.not_ge
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with rfl|h
    · simp [R]
    exact if_neg h.not_ge
  refine ⟨Q,R,Arc.global ?_,e⟩
  rw [← Iic_union_Ici (a := (0:ℝ))]
  exact b.union a isClosed_Iic isClosed_Ici

theorem Quarter.no_stick (Q : Quarter f q v T a) (m : Arc f q v (Icc 0 T))
    (odd : ∀ x, f (-x) = -f x) (hh : 0 < h)
    (p : ∀ q v, Motion f q v → |q h| = |q 0|) : f a ≠ 0 := by
  intro z
  let u := fun t => if t ≤ T then q t else a
  let w := fun t => if t ≤ T then v t else 0
  have l : Arc f u w (Icc 0 T) := m.congr (fun _ ht => if_pos ht.2)
    (fun _ ht => if_pos ht.2)
  have r : Arc f u w (Ici T) := by
    have c : Arc f (fun _ => a) (fun _ => 0) (Ici T) :=
      fun t _ => ⟨(hasDerivAt_const t a).hasDerivWithinAt,
        by rw [z]; exact (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt⟩
    apply c.congr
    · intro t ht
      rcases (show T ≤ t from ht).eq_or_lt with rfl|h
      · simp [u,Q.turn]
      exact if_neg h.not_ge
    intro t ht
    rcases (show T ≤ t from ht).eq_or_lt with rfl|h
    · simp [w,Q.rest]
    exact if_neg h.not_ge
  have k := l.union r isClosed_Icc isClosed_Ici
  rw [Icc_union_Ici_eq_Ici Q.time.le] at k
  have u0 : u 0 = 0 := by simp [u,Q.time.le,Q.start]
  obtain ⟨y,r,my,e⟩ := k.odd_extension odd u0
  have d := p y r my
  rw [e hh.le,e (mem_Ici.mpr le_rfl),u0,abs_zero,abs_eq_zero] at d
  have pos : 0 < u h := by
    unfold u
    split_ifs with ht
    · rw [← Q.start]
      exact Q.strict (left_mem_Icc.mpr Q.time.le) ⟨hh.le,ht⟩ hh
    exact Q.amp
  exact pos.ne' d

assert_kernel_only Arc.odd_extension
assert_kernel_only Quarter.no_stick



end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
