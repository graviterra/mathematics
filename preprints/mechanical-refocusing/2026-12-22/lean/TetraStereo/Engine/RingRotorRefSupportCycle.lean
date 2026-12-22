import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportRepeat

/-!
# Reflection at a turn and sign reversal at a zero
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff



variable {f V q v : ℝ → ℝ} {T a h t x : ℝ}

theorem Quarter.half (Q : Quarter f q v T a) (m : Arc f q v (Icc 0 T)) :
    ∃ y w, Arc f y w (Icc 0 (2*T)) ∧ y 0 = 0 ∧ y (2*T) = 0 ∧
      w (2*T) = -w 0 ∧ ∀ t ∈ Ioo (0:ℝ) (2*T), 0 < y t := by
  let y := fun t => if t ≤ T then q t else q (2*T-t)
  let w := fun t => if t ≤ T then v t else -v (2*T-t)
  have h := Q.time
  have h' : T < 2*T := by linarith
  have l : Arc f y w (Icc 0 T) :=
    m.congr (fun _ ht => if_pos ht.2) (fun _ ht => if_pos ht.2)
  have r : Arc f y w (Icc T (2*T)) := by
    have mp : MapsTo (fun t => 2*T-t) (Icc T (2*T)) (Icc 0 T) := by
      intro t ht
      exact ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩
    apply (m.reverse _ mp).congr
    · intro t ht
      rcases ht.1.eq_or_lt with rfl|b
      · simp [y,show 2*T-T=T by ring]
      exact if_neg b.not_ge
    intro t ht
    rcases ht.1.eq_or_lt with rfl|b
    · simp [w,show 2*T-T=T by ring,Q.rest]
    exact if_neg b.not_ge
  have a := l.union r isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc h.le h'.le] at a
  refine ⟨y,w,a,by simp [y,h.le,Q.start],by simp [y,h'.not_ge,Q.start],
    by simp [w,h'.not_ge,h.le],?_⟩
  have pos (s : ℝ) (hs : s ∈ Ioc 0 T) : 0 < q s :=
    lt_of_eq_of_lt Q.start.symm (Q.strict (left_mem_Icc.mpr h.le) (Ioc_subset_Icc_self hs) hs.1)
  intro t ht
  unfold y
  split_ifs with b
  · exact pos t ⟨ht.1,b⟩
  exact pos _ ⟨sub_pos.mpr ht.2,by linarith⟩

theorem Arc.full_cycle (m : Arc f q v (Icc 0 T)) (h : 0 < T)
    (z : q 0 = 0) (e : q T = 0) (d : v T = -v 0)
    (pos : ∀ t ∈ Ioo 0 T, 0 < q t) (odd : ∀ x, f (-x) = -f x) :
    ∃ y w, Arc f y w (Icc 0 (2*T)) ∧ y 0 = 0 ∧ y (2*T) = y 0 ∧
      w (2*T) = w 0 ∧ ∀ t ∈ Ico (0:ℝ) (2*T), y t = 0 → t = 0 ∨ t = T := by
  let y := fun t => if t ≤ T then q t else -q (t+-T)
  let w := fun t => if t ≤ T then v t else -v (t+-T)
  have h' : T < 2*T := by linarith
  have l : Arc f y w (Icc 0 T) :=
    m.congr (fun _ ht => if_pos ht.2) (fun _ ht => if_pos ht.2)
  have r : Arc f y w (Icc T (2*T)) := by
    have mp : MapsTo (fun t => t+-T) (Icc T (2*T)) (Icc 0 T) := by
      intro t ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    apply ((m.shift _ mp).neg odd).congr
    · intro t ht
      rcases ht.1.eq_or_lt with rfl|b
      · simp [y,z,e]
      exact if_neg b.not_ge
    intro t ht
    rcases ht.1.eq_or_lt with rfl|b
    · simp [w,d]
    exact if_neg b.not_ge
  have a := l.union r isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc h.le h'.le] at a
  have k : 2*T+-T = T := by ring
  refine ⟨y,w,a,by simp [y,h.le,z],by simp [y,h'.not_ge,h.le,k,e,z],
    by simp [w,h'.not_ge,h.le,k,d],?_⟩
  intro t ht h0
  rcases ht.1.eq_or_lt with l|l
  · exact Or.inl l.symm
  rcases lt_trichotomy t T with b|b|b
  · exact False.elim ((pos t ⟨l,b⟩).ne' ((if_pos b.le).symm.trans h0))
  · exact Or.inr b
  have k := pos (t+-T) ⟨by linarith,by linarith [ht.2]⟩
  simp [y,b.not_ge,k.ne'] at h0

assert_kernel_only Quarter.half
assert_kernel_only Arc.full_cycle



end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
