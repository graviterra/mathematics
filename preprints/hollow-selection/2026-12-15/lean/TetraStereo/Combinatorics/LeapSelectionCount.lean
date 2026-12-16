import Mathlib.Data.Fintype.Sum
import TetraStereo.Combinatorics.LeapSelectionClasses

/-! # Exact role counts and congruences at all prime-power precisions -/

namespace EmptySimplex.Leap.Selection

open Finset EmptySimplex.Contraction
open scoped Classical

variable {p k M : ℕ} [Fact p.Prime]

abbrev Solutions (M : ℕ) (x : Fin p → Space p k) :=
  {y : Fin p → Point p k M // (∀ i, y i ∈ support M (x i)) ∧ (∑ i, y i) = 0}

noncomputable instance instSolutions (x : Fin p → Space p k) : Fintype (Solutions M x) := by
  letI : Fintype (Coordinate p k M) := by unfold Coordinate; infer_instance
  letI : Fintype (Point p k M) := by unfold Point; infer_instance
  letI : Fintype (Fin p → Point p k M) := inferInstance
  exact Fintype.ofInjective (fun z : Solutions M x ↦ z.val) Subtype.val_injective

abbrev Rows (M : ℕ) (x : Fin p → Space p k) := {t : Fin p → Role p k M // Good x t}
abbrev ConstantRows (M : ℕ) (x : Fin p → Space p k) := {t : Rows M x // Same t.val}
abbrev MixedRows (M : ℕ) (x : Fin p → Space p k) := {t : Rows M x // ¬ Same t.val}

variable {x : Fin p → Space p k} {d : Fin k} {s a : Fin (p-1)}

theorem count_rows (hp : 2 < p) (x : Fin p → Space p k) : Fintype.card (Solutions M x) = Fintype.card (Rows M x) := by
  let f : Rows M x → Solutions M x := fun t ↦
    ⟨fun i ↦ row (x i) (t.val i), fun i ↦ ⟨t.val i,t.property.1 i,rfl⟩,t.property.2⟩
  symm
  apply Fintype.card_congr
  apply Equiv.ofBijective f
  constructor
  · intro t u ht
    apply Subtype.ext
    funext i
    exact row_injective hp (x i) (congrFun (congrArg Subtype.val ht) i)
  · rintro ⟨y,hm,hz⟩
    have hh (i : Fin p) : ∃ t, allowed (x i) t ∧ y i = row (x i) t := hm i
    choose t h₁ h₂ using hh
    have e := funext h₂
    exact ⟨⟨t,h₁,e ▸ hz⟩,Subtype.ext e.symm⟩

abbrev MonoKeys (M : ℕ) [NeZero M] (x : Fin p → Space p k) :=
  {k : Fin k × Fin (p-1) × Fin (p-1) × Fin p //
    ∀ i, allowed (x i) (some (k.1,k.2.1,k.2.2.1,k.2.2.2,(0 : Fin M)))}

theorem count_mono [NeZero M] (hx : ∑ i, x i = 0) :
    Fintype.card (ConstantRows M x) = Fintype.card (MonoKeys M x) * M + 1 := by
  let f : Option (MonoKeys M x × Fin M) → ConstantRows M x
    | none => ⟨⟨fun _ ↦ none,mono_good hx (fun _ ↦ trivial)⟩,fun _ _ ↦ rfl⟩
    | some (k,h) =>
      ⟨⟨fun _ ↦ some (k.val.1,k.val.2.1,k.val.2.2.1,k.val.2.2.2,h),
        mono_good hx k.property⟩,fun _ _ ↦ rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      have he := congrFun (congrArg (fun t : ConstantRows M x ↦ t.val.val) h) 0
      rcases u with _ | ⟨⟨⟨d,s,a,j⟩,hp⟩,w⟩ <;>
        rcases v with _ | ⟨⟨⟨d',s',a',j'⟩,hp'⟩,w'⟩ <;> simp [f] at he ⊢
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he
      exact ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩
    · rintro ⟨⟨t,ht⟩,hs⟩
      have h0 (i : Fin p) : t i = t 0 := hs i 0
      cases he : t 0 with
      | none =>
        refine ⟨none,Subtype.ext (Subtype.ext (funext fun i ↦ ?_))⟩
        exact ((h0 i).trans he).symm
      | some u =>
        rcases u with ⟨d,s,a,j,h⟩
        have ha (i : Fin p) : allowed (x i) (some (d,s,a,j,h)) := by
          rw [← he, ← h0 i]
          exact ht.1 i
        let k : MonoKeys M x := ⟨(d,s,a,j),ha⟩
        refine ⟨some (k,h),Subtype.ext (Subtype.ext (funext fun i ↦ ?_))⟩
        exact ((h0 i).trans he).symm
  simpa only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin] using
    (Fintype.card_congr (Equiv.ofBijective f hf)).symm

abbrev Matching (P Q : Fin p → Prop) :=
  {e : Equiv.Perm (Fin p) // ∀ i, P i ↔ Q (e i)}

noncomputable def restrictMatch (P Q : Fin p → Prop) :
    Matching P Q ≃ ((Subtype P ≃ Subtype Q) ×
      ({i // ¬ P i} ≃ {i // ¬ Q i})) where
  toFun e := (e.val.subtypeEquiv e.property,
    e.val.subtypeEquiv (fun i ↦ not_congr (e.property i)))
  invFun f := ⟨Equiv.subtypeCongr f.1 f.2,by
    intro i
    by_cases hi : P i
    · have he : Equiv.subtypeCongr f.1 f.2 i = (f.1 ⟨i,hi⟩).val := by
        simp [Equiv.subtypeCongr,hi]
      rw [he]
      exact iff_of_true hi (f.1 ⟨i,hi⟩).property
    · have he : Equiv.subtypeCongr f.1 f.2 i = (f.2 ⟨i,hi⟩).val := by
        simp [Equiv.subtypeCongr,hi]
      rw [he]
      exact iff_of_false hi (f.2 ⟨i,hi⟩).property⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : P i <;> simp [Equiv.subtypeCongr,hi]
  right_inv f := by
    apply Prod.ext
    · apply Equiv.ext
      rintro ⟨i,hi⟩
      apply Subtype.ext
      simp [Equiv.subtypeCongr,hi]
    · apply Equiv.ext
      rintro ⟨i,hi⟩
      apply Subtype.ext
      simp [Equiv.subtypeCongr,hi]

omit [Fact p.Prime] in
theorem count_matching (hc : Cut x d s a) :
    Fintype.card (Matching (fun i ↦ (x i d).val = s.val) (fun j ↦ j.val ≤ a.val)) =
      (a.val+1).factorial * (p-1-a.val).factorial := by
  let P : Fin p → Prop := fun i ↦ (x i d).val = s.val
  let Q : Fin p → Prop := fun j ↦ j.val ≤ a.val
  have hP : Fintype.card (Subtype P) = a.val + 1 := by
    simpa only [Fintype.card_subtype,P] using hc.2.2
  have hQ : Fintype.card (Subtype Q) = a.val + 1 := by
    simpa only [Fintype.card_subtype,Q] using low_card a
  let e := Fintype.equivOfCardEq (hP.trans hQ.symm)
  change Fintype.card (Matching P Q) = _
  rw [Fintype.card_congr (restrictMatch P Q), Fintype.card_prod, Fintype.card_equiv e,
    Fintype.card_equiv (Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,hP,hQ])),
    Fintype.card_subtype_compl,hP, Fintype.card_fin, show p-(a.val+1) = p-1-a.val by omega]

theorem count_mixed [NeZero M] (hp : 2 < p) (hx : ∑ i, x i = 0) (hc : Cut x d s a) :
    Fintype.card (MixedRows M x) = shared M a * ((a.val+1).factorial * (p-1-a.val).factorial) := by
  let C := Matching (fun i ↦ (x i d).val = s.val) (fun j ↦ j.val ≤ a.val)
  let lift (h : Fin (shared M a)) : Fin M := ⟨h.val,lt_of_lt_of_le h.isLt (shared_lt M a)⟩
  let f (z : Fin (shared M a) × C) : MixedRows M x :=
    ⟨⟨Seq d s a (lift z.1) z.2.val,
      seq_good hx hc z.2.val.bijective z.1.isLt z.2.property⟩,by
        intro he
        let one : Fin p := ⟨1,by omega⟩
        have hh : z.2.val 0 = z.2.val one := by
          have e := he 0 one
          simpa [Seq] using e
        have h1 : (0 : Fin p) ≠ one := by intro e; have := congrArg Fin.val e; simp [one] at this
        exact h1 (z.2.val.injective hh)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v e
      have e' : Seq d s a (lift u.1) u.2.val = Seq d s a (lift v.1) v.2.val :=
        congrArg (fun r : MixedRows M x ↦ r.val.val) e
      obtain ⟨h₁,h₂⟩ := seq_inj e'
      exact Prod.ext (Fin.ext (congrArg (fun i : Fin M ↦ i.val) h₁))
        (Subtype.ext (Equiv.ext (fun i ↦ congrFun h₂ i)))
    · rintro ⟨⟨t,ht⟩,hn⟩
      obtain ⟨d',s',a',h,j,he,hh,hj⟩ := decompose ht hn
      subst t
      obtain ⟨hc',hf'⟩ := cut_of_seq ht hj
      obtain ⟨rfl,rfl,rfl⟩ := hc.unique hc'
      exact ⟨(⟨h.val,hh⟩,⟨Equiv.ofBijective j hj,hf'⟩),rfl⟩
  have hh : Fintype.card C = (a.val+1).factorial * (p-1-a.val).factorial := count_matching hc
  rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_prod, Fintype.card_fin, hh]

theorem partition (hp : 2 < p) (x : Fin p → Space p k) :
    Fintype.card (Solutions M x) = Fintype.card (ConstantRows M x) + Fintype.card (MixedRows M x) := by
  rw [count_rows hp,← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (fun t : Rows M x ↦ Same t.val)).symm

theorem no_mixed {t : Fin p → Role p k M} (hx : Same x) (ht : Good x t) : Same t := by
  by_contra hn
  obtain ⟨d,s,a,h,j,he,_,hj⟩ := decompose ht hn
  subst t
  exact (cut_of_seq ht hj).1.varies fun i l ↦ congrFun (hx i l) d

theorem modular [NeZero M] {s : ℕ} (hp : 2 < p) (hM : M = p^s) (hm : 1 < M) (x : Fin p → Space p k) :
    Fintype.card (Solutions M x) % M = if Same x then 1 else 0 := by
  by_cases hx : ∑ i, x i = 0
  · rw [partition hp, count_mono hx]
    by_cases he : Same x
    · have hem : IsEmpty (MixedRows M x) :=
        ⟨fun t ↦ t.property (no_mixed he t.val.property)⟩
      simp [he,Nat.add_mod,Nat.mod_eq_of_lt hm]
    · obtain ⟨d,s,a,hc⟩ := exists_cut he
      rw [if_neg he,count_mixed hp hx hc,add_assoc]
      have hc' := cancellation hM a
      rw [Nat.add_mod, Nat.mul_mod_left]
      change (0 + (1 + shared M a * ways a) % M) % M = 0
      rw [hc',zero_add,Nat.zero_mod]
  · have hem : IsEmpty (Rows M x) := ⟨fun t ↦ hx (good_raw t.property)⟩
    have hns : ¬ Same x := by
      intro he
      apply hx
      calc
        _ = ∑ _ : Fin p, x 0 := sum_congr rfl fun i _ ↦ he i 0
        _ = 0 := by
          rw [sum_const,card_univ,Fintype.card_fin]
          funext l
          simp only [Pi.smul_apply,Pi.zero_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    rw [count_rows hp, Fintype.card_eq_zero_iff.mpr hem, if_neg hns,Nat.zero_mod]

assert_kernel_only count_rows
assert_kernel_only count_mono
assert_kernel_only count_matching
assert_kernel_only count_mixed
assert_kernel_only modular

end EmptySimplex.Leap.Selection
