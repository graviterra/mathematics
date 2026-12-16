import TetraStereo.Combinatorics.UniversalNerveCapacity
import TetraStereo.Combinatorics.UniversalNerveLeast
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Paired rotations, exact multiplicities and an adversary deleting prime witnesses -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

abbrev Word (b : ℕ) := Fin b → Bool
abbrev Label (b : ℕ) := Fin b × Bool

def Legal (n : ℕ) (k : Label b → ℕ) : Prop :=
  Function.Injective k ∧ ∀ l, 0 < k l ∧ k l < n

def hits (n : ℕ) (k : Label b → ℕ) (x : Word b) : Finset ℕ :=
  n.primeFactors.filter fun p => ∀ i, p ∣ k (i,x i)

def Programs (n : ℕ) (g : Word b → ℕ) : Prop :=
  ∃ k : Label b → ℕ, Legal n k ∧ ∀ x, (hits n k x).card = g x

def Exact (b d n : ℕ) : Prop :=
  3 ≤ n ∧ ∀ g : Word b → ℕ, (∀ x, g x ≤ d) → Programs n g

def Robust (b d n : ℕ) : Prop :=
  3 ≤ n ∧ ∀ A : Word b → Prop, ∃ k : Label b → ℕ, Legal n k ∧
    ∀ x, (A x → d ≤ (hits n k x).card) ∧ (¬ A x → hits n k x = ∅)

theorem deletion_iff (S : Finset ℕ) (A : Prop) (hd : 0 < d) :
    ((A → d ≤ S.card) ∧ (¬ A → S = ∅)) ↔
    ∀ T : Finset ℕ, T.card < d → (A ↔ (S \ T).Nonempty) := by
  constructor
  · intro h T ht
    constructor
    · intro a
      apply card_pos.mp
      rw [card_sdiff]
      have := card_le_card (inter_subset_left (s₁ := T) (s₂ := S))
      have := h.1 a
      omega
    · intro ok
      by_contra ha
      simp [h.2 ha] at ok
  intro h
  constructor
  · intro a
    by_contra! lt
    simpa using (h S lt).mp a
  · intro ha
    apply not_nonempty_iff_eq_empty.mp
    simpa using mt (h ∅ (by simpa)).mpr ha

theorem exact_robust (h : Exact b d n) : Robust b d n := by
  classical
  refine ⟨h.1,fun A => ?_⟩
  obtain ⟨k,ok,hk⟩ := h.2 (fun x => if A x then d else 0) (fun x => by dsimp; split <;> omega)
  exact ⟨k,ok,fun x => ⟨fun a => by simp [hk,a],
    fun a => card_eq_zero.mp (by simp [hk,a])⟩⟩

def phase (x : Word b) := (univ.filter fun i => x i = true).card % 2 = 0

def put (x : Word b) (i : Fin b) (v : Bool) : Word b := fun j => if j = i then v else x j

@[simp] theorem put_self (x : Word b) (i : Fin b) (v : Bool) : put x i v i = v := by
  simp [put]

theorem phase_change (x : Word b) (i : Fin b) (v : Bool) (ne : x i ≠ v) :
    ¬ (phase x ↔ phase (put x i v)) := by
  let s := univ.filter fun j => x j = true
  let t := univ.filter fun j => put x i v j = true
  change ¬ (s.card % 2 = 0 ↔ t.card % 2 = 0)
  cases v
  · have e : t = s.erase i := by
      ext j
      by_cases a : j = i <;> simp [s,t,put,a]
    have h : i ∈ s := by simp [s,show x i = true by cases c : x i <;> simp_all]
    rw [e,card_erase_of_mem h]
    have := card_pos.mpr (show s.Nonempty from ⟨i,h⟩)
    omega
  · have e : t = insert i s := by
      ext j
      by_cases a : j = i <;> simp [s,t,put,a]
    have h : i ∉ s := by simp [s,ne]
    rw [e,card_insert_of_notMem h]
    omega

/-- Mixing two distinct words in one prime row would also accept a single-bit flip. -/
theorem parity_obstruction (A : Word b → Prop)
    (flip : ∀ x i v, x i ≠ v → A x → ¬ A (put x i v))
    (k : Label b → ℕ) (h : ∀ x, (A x → d ≤ (hits n k x).card) ∧
      (¬ A x → hits n k x = ∅)) [DecidablePred A] :
    (univ.filter A).card * d ≤ n.primeFactors.card := by
  have dis : (↑(univ.filter A) : Set (Word b)).PairwiseDisjoint (hits n k) := by
    intro x hx y _ ne
    apply disjoint_left.mpr
    intro p px py
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! eq
      exact ne (funext eq)
    have a := flip x i (y i) hi (mem_filter.mp hx).2
    have good : p ∈ hits n k (put x i (y i)) := by
      refine mem_filter.mpr ⟨(mem_filter.mp px).1,fun j => ?_⟩
      by_cases e : j = i
      · subst j
        rw [put_self]
        exact (mem_filter.mp py).2 i
      simpa [put,e] using (mem_filter.mp px).2 j
    rw [(h _).2 a] at good
    exact notMem_empty _ good
  have sub : (univ.filter A).biUnion (hits n k) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hx).1
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  have l : ∑ _x ∈ univ.filter A, d ≤ ∑ x ∈ univ.filter A, (hits n k x).card :=
    sum_le_sum fun x hx => (h x).1 (mem_filter.mp hx).2
  simpa [sum_const] using l.trans le

theorem lower (hb : 0 < b) (h : Robust b d n) :
    2^(b-1) * d ≤ n.primeFactors.card := by
  classical
  obtain ⟨k,_,hk⟩ := h.2 phase
  obtain ⟨l,_,hl⟩ := h.2 (fun x => ¬ phase x)
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Word b))) phase
  have e : 2^b = 2^(b-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hb]
  simp only [Finset.card_univ,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,e] at c
  by_cases a : 2^(b-1) ≤ (univ.filter (@phase b)).card
  · exact (Nat.mul_le_mul_right d a).trans (parity_obstruction phase
      (fun x i v ne u w => phase_change x i v ne (iff_of_true u w)) k hk)
  have a' : 2^(b-1) ≤ (univ.filter fun x : Word b => ¬ phase x).card := by
    have aux : ∀ r s t : ℕ, s + t = r * 2 → ¬ r ≤ s → r ≤ t := by omega
    exact aux _ _ _ c a
  exact (Nat.mul_le_mul_right d a').trans (parity_obstruction _
    (fun x i v ne u w => phase_change x i v ne (iff_of_false u w)) l hl)

assert_kernel_only deletion_iff
assert_kernel_only exact_robust
assert_kernel_only phase_change
assert_kernel_only parity_obstruction
assert_kernel_only lower

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
