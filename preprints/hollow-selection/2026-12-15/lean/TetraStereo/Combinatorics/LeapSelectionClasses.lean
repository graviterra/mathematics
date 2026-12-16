import TetraStereo.Combinatorics.LeapSelectionSlots
import Mathlib.Order.Interval.Finset.Fin

/-! # The unique first split of an ordered mixed tuple -/

namespace EmptySimplex.Leap.Selection

open Finset EmptySimplex.Contraction
open scoped Classical

variable {p k M : ℕ} [Fact p.Prime]

def Good (x : Fin p → Space p k) (t : Fin p → Role p k M) : Prop :=
  (∀ i, allowed (x i) (t i)) ∧ (∑ i, row (x i) (t i)) = 0

def Cut (x : Fin p → Space p k) (d : Fin k) (s a : Fin (p-1)) : Prop :=
  (∀ l, l < d → Same (fun i ↦ x i l)) ∧
  (∀ i, s.val ≤ (x i d).val) ∧
  #{i | (x i d).val = s.val} = a.val + 1

def Seq (d : Fin k) (s a : Fin (p-1)) (h : Fin M) (j : Fin p → Fin p) : Fin p → Role p k M :=
  fun i ↦ some (d,s,a,j i,h)

def Fits (x : Fin p → Space p k) (d : Fin k) (s a : Fin (p-1)) (j : Fin p → Fin p) : Prop :=
  ∀ i, (x i d).val = s.val ↔ (j i).val ≤ a.val

variable {x : Fin p → Space p k} {t : Fin p → Role p k M} {d : Fin k} {s a : Fin (p-1)} {h : Fin M}

theorem good_raw (ht : Good x t) : ∑ i, x i = 0 := by
  funext l
  have e := congrFun ht.2 (.inl l)
  simpa [sum_apply,row,fixedPart,linearPart] using e

theorem mono_good (hx : ∑ i, x i = 0) {u : Role p k M} (ha : ∀ i, allowed (x i) u) :
    Good x (fun _ ↦ u) := by
  refine ⟨ha, ?_⟩
  simp only [row, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← map_sum, hx,
    map_zero,add_zero]
  funext j
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem seq_inj {j j' : Fin p → Fin p} {h' : Fin M}
    (he : Seq d s a h j = Seq d s a h' j') : h = h' ∧ j = j' := by
  have hp (i : Fin p) : j i = j' i ∧ h = h' := by
    simpa [Seq] using congrFun he i
  exact ⟨(hp 0).2,funext fun i ↦ (hp i).1⟩

theorem decompose (ht : Good x t) (hn : ¬ Same t) :
    ∃ d s a h j, t = Seq d s a h j ∧ h.val < shared M a ∧ Function.Bijective j := by
  have he := tags_equal ht.2
  have h0 : t 0 ≠ none := by
    intro hz
    have hz' (i : Fin p) : t i = none := tag_zero.mp ((he i 0).trans (tag_zero.mpr hz))
    exact hn fun i l ↦ (hz' i).trans (hz' l).symm
  obtain ⟨⟨d,s,a,j₀,h⟩,hs⟩ := Option.ne_none_iff_exists'.mp h0
  have hex (i : Fin p) : ∃ j : Fin p, t i = some (d,s,a,j,h) ∧ (h.val < shared M a ∨ j = j₀) := by
    have e := he i 0
    change tag (t i) = tag (t 0) at e
    rw [hs] at e
    cases hi : t i with
    | none =>
      rw [hi] at e
      have hh := tag_zero.mp e.symm
      contradiction
    | some role =>
      rcases role with ⟨d',s',a',j,h'⟩
      rw [hi] at e
      obtain ⟨rfl,rfl,rfl,rfl,hy⟩ := read_tag e
      exact ⟨j,rfl,hy⟩
  choose j hj hp using hex
  have hc : t = Seq d s a h j := funext hj
  subst t
  have nj : ¬ Same j := by
    intro hsame
    exact hn fun i l ↦ congrArg (fun u ↦ some (d,s,a,u,h)) (hsame i l)
  have hm (u : Fin p) : ∑ i, marker (j i) u = 0 := by
    have hh := congrFun ht.2 (.inr (.inr (.inl u)))
    simpa only [sum_apply, Seq,row_marker,Pi.zero_apply] using hh
  have hb := (marker_classify j hm).resolve_left nj
  refine ⟨d,s,a,h,j,rfl,?_,hb⟩
  by_contra hno
  exact nj fun i l ↦ ((hp i).resolve_left hno).trans ((hp l).resolve_left hno).symm

theorem prefix_eq {j : Fin p → Fin p} (ht : Good x (Seq d s a h j)) (hj : Function.Bijective j)
    (l : Fin k) (hl : l < d) : Same (fun i ↦ x i l) := by
  let e := Equiv.ofBijective j hj
  have he (u : Fin p) : x (e.symm u) l = x (e.symm 0) l := by
    apply sub_eq_zero.mp
    rw [← sum_marker e u (fun i ↦ x i l)]
    have eq := congrFun ht.2 (.inr (.inl (u,l)))
    simpa [sum_apply,row,linearPart,fixedPart,Seq,prefixFactor,hl,e] using eq
  have all (i : Fin p) : x i l = x (e.symm 0) l := by
    simpa using he (e i)
  exact fun i j ↦ (all i).trans (all j).symm

omit [Fact p.Prime] in
theorem low_card (a : Fin (p-1)) : #{j : Fin p | j.val ≤ a.val} = a.val + 1 := by
  let b : Fin p := ⟨a.val,by omega⟩
  rw [show ({j : Fin p | j.val ≤ a.val} : Finset (Fin p)) = Iic b by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Iic]
    rfl]
  exact Fin.card_Iic b

theorem cut_of_seq {j : Fin p → Fin p} (ht : Good x (Seq d s a h j)) (hj : Function.Bijective j) :
    Cut x d s a ∧ Fits x d s a j := by
  have ht' (i : Fin p) := ht.1 i
  simp only [Seq, allowed] at ht'
  have he (i : Fin p) : s.val ≤ (x i d).val ∧ ((x i d).val = s.val ↔ (j i).val ≤ a.val) := by
    have hh := ht' i
    split at hh <;> omega
  refine ⟨⟨prefix_eq ht hj, fun i ↦ (he i).1,?_⟩,fun i ↦ (he i).2⟩
  rw [← low_card a]
  apply Finset.card_equiv (Equiv.ofBijective j hj)
  intro i
  simpa using (he i).2

theorem seq_good {j : Fin p → Fin p} (hx : ∑ i, x i = 0) (hc : Cut x d s a)
    (hj : Function.Bijective j) (hh : h.val < shared M a) (hf : Fits x d s a j) :
    Good x (Seq d s a h j) := by
  constructor
  · intro i
    simp only [Seq,allowed]
    have hm := hc.2.1 i
    have he := hf i
    split <;> omega
  funext z
  rcases z with l | ⟨u,l⟩ | u | bit
  · simpa [sum_apply,row,fixedPart,linearPart] using congrFun hx l
  · by_cases hl : l < d
    · have hs := sum_marker (Equiv.ofBijective j hj) u (fun i ↦ x i l)
      have hu := hc.1 l hl
      rw [show x ((Equiv.ofBijective j hj).symm u) l =
          x ((Equiv.ofBijective j hj).symm 0) l from hu _ _,sub_self] at hs
      simpa [sum_apply,row,fixedPart,linearPart,prefixFactor,Seq,hl] using hs
    · simp [sum_apply,row,fixedPart,linearPart,prefixFactor,Seq,hl]
  · have hs := sum_marker (Equiv.ofBijective j hj) u (fun _ ↦ 1)
    simpa [sum_apply,Seq,row_marker] using hs
  · simp [sum_apply,Seq,row_tag,tag,hh,nsmul_eq_mul]

omit [Fact p.Prime] in
theorem Cut.witness (h : Cut x d s a) : ∃ i, (x i d).val = s.val := by
  have hp : 0 < #{i | (x i d).val = s.val} := by rw [h.2.2]; omega
  obtain ⟨i,hi⟩ := card_pos.mp hp
  exact ⟨i,(mem_filter.mp hi).2⟩

omit [Fact p.Prime] in
theorem Cut.varies (h : Cut x d s a) : ¬ Same (fun i ↦ x i d) := by
  intro he
  obtain ⟨i,hi⟩ := h.witness
  have hall (j : Fin p) : (x j d).val = s.val := by
    exact (congrArg ZMod.val (he j i)).trans hi
  have hh := h.2.2
  simp [hall] at hh
  omega

omit [Fact p.Prime] in
theorem Cut.unique {d' : Fin k} {s' a' : Fin (p-1)} (h : Cut x d s a) (h' : Cut x d' s' a') :
    d = d' ∧ s = s' ∧ a = a' := by
  have hd : d = d' := le_antisymm
    (le_of_not_gt (fun hlt ↦ h'.varies (h.1 d' hlt)))
    (le_of_not_gt (fun hlt ↦ h.varies (h'.1 d hlt)))
  subst d'
  obtain ⟨i,hi⟩ := h.witness
  obtain ⟨j,hj⟩ := h'.witness
  have hb := h.2.1 j
  have hc := h'.2.1 i
  have hs : s = s' := by omega
  subst s'
  have ha := h.2.2.symm.trans h'.2.2
  exact ⟨rfl,rfl,by omega⟩

theorem exists_cut (hx : ¬ Same x) : ∃ d s a, Cut x d s a := by
  let D := univ.filter fun l : Fin k ↦ ¬ Same (fun i ↦ x i l)
  have hd : D.Nonempty := by
    by_contra hn
    apply hx
    intro i j
    funext l
    by_contra hne
    exact hn ⟨l,mem_filter.mpr ⟨mem_univ _,fun h ↦ hne (h i j)⟩⟩
  let d := D.min' hd
  have hn : ¬ Same (fun i ↦ x i d) := (mem_filter.mp (D.min'_mem hd)).2
  have hl (l : Fin k) (hh : l < d) : Same (fun i ↦ x i l) := by
    by_contra h
    exact not_le_of_gt hh (D.min'_le l (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i : Fin p ↦ (x i d).val) univ_nonempty
  have hle (j : Fin p) := hi j (mem_univ _)
  have hl' : (x i d).val < p-1 := by
    by_contra! he
    apply hn
    intro j k
    have hj := hle j
    have hk := hle k
    have hj' := (x j d).val_lt
    have hk' := (x k d).val_lt
    apply ZMod.val_injective
    dsimp
    omega
  let s : Fin (p-1) := ⟨(x i d).val, hl'⟩
  let C := univ.filter fun j : Fin p ↦ (x j d).val = s.val
  have cp : 0 < C.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have cl : C.card < p := by
    by_contra! he
    have he' : C = univ := C.eq_univ_of_card
      (C.card_le_univ.antisymm (by simpa using he))
    have hu (j : Fin p) : (x j d).val = s.val :=
      (mem_filter.mp (show j ∈ C by rw [he']; exact mem_univ _)).2
    exact hn fun j k ↦ ZMod.val_injective p ((hu j).trans (hu k).symm)
  refine ⟨d,s,⟨C.card-1,by omega⟩,hl,hle,?_⟩
  change C.card = C.card - 1 + 1
  omega

assert_kernel_only exists_cut
assert_kernel_only seq_good
assert_kernel_only cut_of_seq

end EmptySimplex.Leap.Selection
