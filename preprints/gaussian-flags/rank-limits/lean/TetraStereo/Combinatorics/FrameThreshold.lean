import TetraStereo.Combinatorics.FrameCode

/-! # Intrinsic partitions for signed finite frames

Above zero take intersections of the retained cuts. At and below zero
generate an equivalence relation by the matchings already forgotten.
The strict versus weak comparisons retain the coordinate at its loss time.
-/
namespace Graviterra.Seed
open SignedOrbit SignedSelection
noncomputable section
variable {s : Finset ℕ} {a : Code} {g : Perm} {b : ℕ → Bool} {w : ℕ → ℝ} {t : ℝ}

def loss (s : Finset ℕ) (b : ℕ → Bool) (w : ℕ → ℝ) (i : ℕ) :=
  if i ∈ s then (if b i then w i else - w i) else 0

def framePath (a : Code) (t : ℝ) : Setoid World :=
  if 0 < t then
    sInf {R | ∃ l : Label, l.sign = true ∧ t ≤ a l ∧ R = l.partition}
  else
    sSup {R | ∃ l : Label, l.sign = false ∧ -t < a l ∧ R = l.partition}

private lemma forget (R : Setoid World) (g : Perm) (d : Finset ℕ)
    (h : ∀ i ∈ d, ∀ x y, (matching i).r x y → R.r (g.val x) (g.val y)) :
    ∀ x y : World, (∀ i ∉ d, x i = y i) → R.r (g.val x) (g.val y) := by
  induction d using Finset.induction_on with
  | empty =>
    intro x y e
    rw [show x = y from funext fun i => e i (by simp)]
  | @insert i d hi ih =>
    intro x y e
    let z : World := fun j => if j = i then y j else x j
    refine R.trans (h i (by simp) x z ?_) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) z y ?_)
    · intro j hj
      exact (if_neg hj).symm
    intro j hj
    by_cases eq : j = i
    · exact if_pos eq
    exact (if_neg eq).trans (e j (by simp [eq,hj]))

private lemma keep_iff (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (i : ℕ) :
    t ≤ loss s b w i ↔ i ∈ s ∧ b i = true ∧ t ≤ w i := by
  by_cases hi : i ∈ s
  · cases h : b i
    · simp [loss,hi,h,not_le.mpr (lt_of_le_of_lt (neg_nonpos.mpr (hw i)) ht)]
    simp [loss,hi,h]
  simp [loss,hi,ht.not_ge]

private lemma drop_iff (hw : ∀ i, 0 ≤ w i) (ht : t ≤ 0) (i : ℕ) :
    loss s b w i < t ↔ i ∈ s ∧ b i = false ∧ -t < w i := by
  by_cases hi : i ∈ s
  · cases h : b i
    · simp [loss,hi,h,neg_lt]
    simp [loss,hi,h,(ht.trans (hw i)).not_gt]
  simp [loss,hi,ht.not_gt]

theorem framePath_frame (s : Finset ℕ) (g : Perm) (b : ℕ → Bool) (hw : ∀ i, 0 ≤ w i)
    (x y : World) (t : ℝ) :
    (framePath (frame s g b w) t).r (g.val x) (g.val y) ↔
      ∀ i, t ≤ loss s b w i → x i = y i := by
  unfold framePath
  by_cases ht : 0 < t
  · rw [if_pos ht,Setoid.sInf_iff]
    constructor
    · intro e i hi
      obtain ⟨hi,hb,hw'⟩ := (keep_iff hw ht i).mp hi
      have r := e _ ⟨axisAt g b i,hb,by rw [frame_at hi]; exact hw',rfl⟩
      rw [axisAt,rename_rel,hb] at r
      exact r
    rintro e _ ⟨l,hl,hl',rfl⟩
    obtain ⟨i,hi,rfl,eq⟩ := frame_nonzero (ht.trans_le hl').ne'
    change b i = true at hl
    rw [axisAt,rename_rel,hl]
    exact e i ((keep_iff hw ht i).mpr ⟨hi,hl,hl'.trans_eq eq⟩)
  · rw [if_neg ht]
    have ht' := le_of_not_gt ht
    constructor
    · let T : Setoid World := { r := fun u v => ∀ i, t ≤ loss s b w i → u i = v i,
                                 iseqv := ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
                                   fun h k i hi => (h i hi).trans (k i hi)⟩ }
      intro e
      have u : (sSup {R | ∃ l : Label, l.sign = false ∧ -t < frame s g b w l ∧
          R = l.partition} : Setoid World) ≤ transport g T := by
        refine sSup_le ?_
        rintro _ ⟨l,hl,hl',rfl⟩
        obtain ⟨i,hi,rfl,eq⟩ := frame_nonzero ((neg_nonneg.mpr ht').trans_lt hl').ne'
        change b i = false at hl
        have d := (drop_iff (s := s) (b := b) hw ht' i).mpr ⟨hi,hl,hl'.trans_eq eq⟩
        rw [axisAt,hl]
        intro x y f j hj
        exact f j (fun eq => (lt_irrefl t) (lt_of_le_of_lt hj (eq.symm ▸ d)))
      have u' : T.r (g.val.symm (g.val x)) (g.val.symm (g.val y)) := u e
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at u'
      exact u'
    intro e
    refine forget _ g (s.filter (fun i => loss s b w i < t)) ?_ x y ?_
    · intro i hi x y r
      obtain ⟨hi,hb,hw'⟩ := (drop_iff hw ht' i).mp (Finset.mem_filter.mp hi).2
      refine (le_sSup (a := (axisAt g b i).partition)
        (s := {R | ∃ l : Label, l.sign = false ∧ -t < frame s g b w l ∧ R = l.partition})
        ⟨axisAt g b i,hb,by rw [frame_at hi]; exact hw',rfl⟩ : _ ≤ _) ?_
      rw [axisAt,rename_rel,hb]
      exact r
    intro i hi
    exact e i (le_of_not_gt fun h => hi
      (Finset.mem_filter.mpr ⟨((drop_iff hw ht' i).mp h).1,h⟩))

#print axioms framePath_frame
end
end Graviterra.Seed
