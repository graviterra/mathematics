import TetraStereo.Combinatorics.EmptySimplexContraction
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Factorial

/-! # Marker and tag tests at arbitrary prime-power precision -/

namespace EmptySimplex.Leap.Selection

open Finset EmptySimplex.Contraction
open scoped Classical

variable {p k M : ℕ} [Fact p.Prime] [NeZero M]

def Same {α : Type} (u : Fin p → α) : Prop := ∀ i j, u i = u j

omit [Fact p.Prime] in
theorem two_value {α : Type} [DecidableEq α] (u : (Fin p) → α) (x y : α)
    (hu : ∀ i, u i = x ∨ u i = y)
    (hu' : ¬ Same u) :
    0 < #{i | u i = x} ∧ #{i | u i = x} < p := by
  constructor
  · by_contra! h
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    apply hu'
    have hy (i : (Fin p)) : u i = y := by
      apply (hu i).resolve_left
      intro hx
      have : i ∈ ({j | u j = x} : Finset (Fin p)) := mem_filter.mpr ⟨mem_univ _, hx⟩
      simp [he] at this
    exact fun i j ↦ (hy i).trans (hy j).symm
  · by_contra! h
    have he : ({j | u j = x} : Finset (Fin p)) = univ :=
      Finset.eq_univ_of_card _ ((card_le_univ _).antisymm (by simpa [Fintype.card_fin] using h))
    apply hu'
    have hx (i : (Fin p)) : u i = x := (mem_filter.mp (show i ∈ ({j | u j = x} : Finset (Fin p))
      from by rw [he]; exact mem_univ _)).2
    exact fun i j ↦ (hx i).trans (hx j).symm


theorem uniform_tags {α : Type} [DecidableEq α] (f : Fin p → α)
    (h : ∀ b, (∑ i, if f i = b then (1 : ZMod p) else 0) = 0) : Same f := by
  have e := h (f 0)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at e
  have hp : 0 < #{i | f i = f 0} := card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hu : ({i | f i = f 0} : Finset (Fin p)) = univ :=
    Finset.eq_univ_of_card _ ((card_le_univ _).antisymm (by
      simpa only [Fintype.card_fin] using Nat.le_of_dvd hp e))
  have he (i : Fin p) : f i = f 0 := (mem_filter.mp (show i ∈ ({l | f l = f 0} : Finset (Fin p))
    from by rw [hu]; exact mem_univ _)).2
  exact fun i l ↦ (he i).trans (he l).symm

def marker (j u : Fin p) : ZMod p :=
  (if j = u then 1 else 0) - (if j = 0 then 1 else 0)

theorem marker_distinct (hp : 2 < p) : Function.Injective (marker (p := p)) := by
  intro j k he
  by_cases hj : j = 0
  · subst j
    by_contra hk
    obtain ⟨u,hu⟩ : ∃ u : Fin p, u ≠ 0 ∧ u ≠ k := by
      by_contra! h
      have hn : (univ : Finset (Fin p)) ⊆ {0,k} := by
        intro u _
        by_cases hu : u = 0
        · simp [hu]
        · simp [h u hu]
      have e := card_le_card hn
      have e' := card_insert_le (0 : Fin p) {k}
      rw [card_univ,Fintype.card_fin] at e
      rw [card_singleton] at e'
      omega
    have e := congrFun he u
    simp [marker,Ne.symm hu.1,Ne.symm hu.2,Ne.symm hk] at e
  by_cases hk : k = 0
  · subst k
    have e := congrFun he j
    simp [marker,hj,Ne.symm hj] at e
    have ht : (2 : ZMod p) = 0 := by
      rw [show (2 : ZMod p) = 1 + 1 from by exact (one_add_one_eq_two).symm]
      exact eq_neg_iff_add_eq_zero.mp e
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa using ht
    exact False.elim ((not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h2)))
  by_contra h
  have e := congrFun he j
  simp [marker,hj,hk,Ne.symm h] at e

theorem marker_classify (j : Fin p → Fin p) (h : ∀ u, ∑ i, marker (j i) u = 0) :
    Same j ∨ Function.Bijective j := by
  let n (b : Fin p) := #{i | j i = b}
  have ee (b : Fin p) : (n b : ZMod p) = (n 0 : ZMod p) := by
    have hh := h b
    simp only [marker, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      mul_one] at hh
    exact sub_eq_zero.mp hh
  by_cases hs : Function.Surjective j
  · exact Or.inr ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨b,hb⟩ := hs
  left
  have hb0 : n b = 0 := by simp [n,hb]
  have hh := (ee (j 0)).trans (ee b).symm
  rw [hb0, Nat.cast_zero, ZMod.natCast_eq_zero_iff] at hh
  have hp : 0 < n (j 0) := card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hu : ({i | j i = j 0} : Finset (Fin p)) = univ :=
    Finset.eq_univ_of_card _ ((card_le_univ _).antisymm (by
      simpa [n] using Nat.le_of_dvd hp hh))
  have he (i : Fin p) : j i = j 0 := (mem_filter.mp (show i ∈ ({l | j l = j 0} : Finset (Fin p))
    from by rw [hu]; exact mem_univ _)).2
  exact fun i l ↦ (he i).trans (he l).symm



theorem sum_marker (e : Equiv.Perm (Fin p)) (u : Fin p) (z : Fin p → ZMod p) :
    ∑ i, marker (e i) u * z i = z (e.symm u) - z (e.symm 0) := by
  simp only [marker, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib,
    e.apply_eq_iff_eq_symm_apply]
  simp

abbrev Role (p k M : ℕ) :=
  Option (Fin k × Fin (p-1) × Fin (p-1) × Fin p × Fin M)
abbrev Tag (p k M : ℕ) :=
  Option (Fin k × Fin (p-1) × Fin (p-1) × Fin M × Option (Fin p))
abbrev Coordinate (p k M : ℕ) := Fin k ⊕ (Fin p × Fin k) ⊕ Fin p ⊕ Tag p k M
abbrev Point (p k M : ℕ) := Coordinate p k M → ZMod p

def ways (a : Fin (p-1)) := (a.val+1).factorial * (p-1-a.val).factorial

def shared (M : ℕ) (a : Fin (p-1)) := (-((ways a : ZMod M)⁻¹)).val

omit [Fact p.Prime] in
theorem shared_lt (M : ℕ) [NeZero M] (a : Fin (p-1)) : shared M a ≤ M :=
  (ZMod.val_lt _).le

theorem cancellation {s : ℕ} (hM : M = p^s) (a : Fin (p-1)) :
    (1 + shared M a * ways a) % M = 0 := by
  have h := Fact.out (p := p.Prime)
  have hc : (ways a).Coprime M := by
    rw [hM]
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply Nat.Coprime.mul_right
    · exact h.coprime_factorial_of_lt (by omega)
    · exact h.coprime_factorial_of_lt (by omega)
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,shared,ZMod.natCast_zmod_val,
    mul_neg,mul_comm _ (ways a : ZMod M),ZMod.coe_mul_inv_eq_one _ hc,add_neg_cancel]

def tag : Role p k M → Tag p k M
  | none => none
  | some (d,t,a,j,h) =>
    some (d,t,a,h,if h.val < shared M a then none else some j)

def allowed (x : Space p k) : Role p k M → Prop
  | none => True
  | some (d,t,a,j,_) =>
    if j.val ≤ a.val then (x d).val = t.val else t.val < (x d).val

def fixedPart (t : Role p k M) : Point p k M
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl u)) =>
    match t with
    | none => 0
    | some (_,_,_,j,_) => marker j u
  | .inr (.inr (.inr b)) => if tag t = b then 1 else 0

def prefixFactor (t : Role p k M) (u : Fin p) (l : Fin k) : ZMod p :=
  match t with
  | none => 0
  | some (d,_,_,j,_) => if l < d then marker j u else 0

def linearPart (t : Role p k M) : Space p k →+ Point p k M where
  toFun x
    | .inl i => x i
    | .inr (.inl (u,l)) => prefixFactor t u l * x l
    | .inr (.inr _) => 0
  map_zero' := by
    funext x
    rcases x with i | ⟨u,l⟩ | v <;> simp
  map_add' := by
    intro x y
    funext z
    rcases z with i | ⟨u,l⟩ | v <;> simp [mul_add]

def row (x : Space p k) (t : Role p k M) : Point p k M := fixedPart t + linearPart t x

def support (M : ℕ) (x : Space p k) : Set (Point p k M) :=
  {y | ∃ t : Role p k M, allowed x t ∧ y = row x t}

omit [NeZero M] in
theorem row_tag (x : Space p k) (t : Role p k M) (b : Tag p k M) :
    row x t (.inr (.inr (.inr b))) = if tag t = b then 1 else 0 := by
  simp [row, fixedPart, linearPart]

omit [NeZero M] in
theorem tags_equal {x : Fin p → Space p k} {t : Fin p → Role p k M}
    (h : (∑ i, row (x i) (t i)) = 0) : Same (fun i ↦ tag (t i)) := by
  refine uniform_tags (fun i ↦ tag (t i)) ?_
  intro b
  have he := congrFun h (.inr (.inr (.inr b)))
  simp only [sum_apply, row_tag, Pi.zero_apply] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  by_cases hb : tag (t i) = b <;> simp [hb]

omit [Fact p.Prime] [NeZero M] in
theorem read_tag {d d' : Fin k} {t t' a a' : Fin (p-1)} {j j' : Fin p} {h h' : Fin M}
    (he : tag (some (d,t,a,j,h)) = tag (some (d',t',a',j',h'))) :
    d = d' ∧ t = t' ∧ a = a' ∧ h = h' ∧ (h.val < shared M a ∨ j = j') := by
  simp only [tag,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl,e⟩ := he
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  split at e
  · exact Or.inl (by assumption)
  · exact Or.inr (Option.some.inj e)

omit [Fact p.Prime] [NeZero M] in
theorem tag_zero {t : Role p k M} : tag t = none ↔ t = none := by
  rcases t with _ | ⟨d,s,a,j,h⟩ <;> simp [tag]

omit [NeZero M] in
theorem row_marker (x : Space p k) (d : Fin k) (s a : Fin (p-1))
    (j : Fin p) (h : Fin M) (u : Fin p) :
    row x (some (d,s,a,j,h)) (.inr (.inr (.inl u))) = marker j u := by
  simp [row, fixedPart, linearPart]

omit [NeZero M] in
theorem row_injective (hp : 2 < p) (x : Space p k) :
    Function.Injective (row (M := M) x) := by
  intro t t' he
  have ht : tag t = tag t' := by
    have hh := congrFun he (.inr (.inr (.inr (tag t'))))
    by_contra hn
    simp [row_tag, hn] at hh
  rcases t with _ | ⟨d,s,a,j,h⟩
  · exact (tag_zero.mp ht.symm).symm
  rcases t' with _ | ⟨d',s',a',j',h'⟩
  · exact tag_zero.mp ht
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := read_tag ht
  have hj : j = j' := by
    apply marker_distinct hp
    funext u
    simpa only [row_marker] using congrFun he (.inr (.inr (.inl u)))
  rw [hj]

assert_kernel_only cancellation
assert_kernel_only marker_classify
assert_kernel_only row_injective

end EmptySimplex.Leap.Selection
