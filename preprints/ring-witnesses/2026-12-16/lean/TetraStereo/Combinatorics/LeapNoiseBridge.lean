import TetraStereo.Combinatorics.UniversalRecoverSchedules
import Mathlib.Data.Fintype.Pi

/-!
# Actual readings with arbitrary errors and marked erasures

The index of a reading is a slot in the schedule, so repeated visits
to a site can be corrupted independently. A missing bit is observable.
Decoding concerns the prime period, allowing several explanations
from different words of the same period.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Noise

open Finset
variable {m n t e p q : ℕ}

abbrev Record (m : ℕ) := Fin m → Option Bool

def erased (y : Record m) := univ.filter fun i => y i = none

def errors (x : Fin m → Bool) (y : Record m) :=
  univ.filter fun i => y i ≠ none ∧ y i ≠ some (x i)

def Fits (t e : ℕ) (x : Fin m → Bool) (y : Record m) : Prop :=
  (erased y).card ≤ e ∧ (errors x y).card ≤ t

instance (t e : ℕ) (x : Fin m → Bool) (y : Record m) : Decidable (Fits t e x y) := by
  unfold Fits
  infer_instance

/-- Every disagreement is either erased or charged to at least one error budget. -/
theorem common_bound {x z : Fin m → Bool} {y : Record m}
    (a : Fits t e x y) (b : Fits t e z y) :
    (univ.filter fun i => x i ≠ z i).card ≤ 2*t+e := by
  have sub : (univ.filter fun i => x i ≠ z i) ⊆ (errors x y ∪ errors z y) ∪ erased y := by
    intro i hi
    have ne := (mem_filter.mp hi).2
    by_cases h : y i = none
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    apply mem_union_left
    by_cases u : y i = some (x i)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h,fun v =>
        ne (Option.some.inj (u.symm.trans v))⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,u⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  have k := card_union_le (errors x y) (errors z y)
  obtain ⟨a₁,a₂⟩ := a
  have b₂ := b.2
  omega

/-- Erase up to e disagreements. On the others copy one or the other
word so each explanation pays at most t errors. Equality is ambiguous. -/
theorem common_record {x z : Fin m → Bool}
    (h : (univ.filter fun i => x i ≠ z i).card ≤ 2*t+e) :
    ∃ y, Fits t e x y ∧ Fits t e z y := by
  let D := univ.filter fun i => x i ≠ z i
  change D.card ≤ 2*t+e at h
  obtain ⟨E,es,ec⟩ := exists_subset_card_eq (min_le_right e D.card)
  obtain ⟨A,asub,ac⟩ := exists_subset_card_eq (min_le_right t (D \ E).card)
  let y : Record m := fun i => if i ∈ E then none else some (if i ∈ A then z i else x i)
  have empty : erased y ⊆ E := by
    intro i hi
    by_contra ne
    simpa [y,ne] using (mem_filter.mp hi).2
  have left : errors x y ⊆ A := by
    intro i hi
    obtain ⟨_,u,v⟩ := mem_filter.mp hi
    have mem : i ∉ E := fun b => u (by simp [y,b])
    by_contra ne
    exact v (by simp [y,mem,ne])
  have right : errors z y ⊆ (D \ E) \ A := by
    intro i hi
    obtain ⟨_,u,v⟩ := mem_filter.mp hi
    have mem : i ∉ E := fun b => u (by simp [y,b])
    have na : i ∉ A := fun b => v (by simp [y,mem,b])
    have bad : x i ≠ z i := fun eq => v (by simp [y,mem,na,eq])
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,bad⟩,mem⟩,na⟩
  have eh := (card_le_card empty).trans (ec.le.trans (min_le_left _ _))
  refine ⟨y,⟨eh,(card_le_card left).trans (ac.le.trans (min_le_left _ _))⟩,
    eh,(card_le_card right).trans ?_⟩
  rw [card_sdiff_of_subset asub,ac,card_sdiff_of_subset es,ec]
  omega

theorem ambiguity_iff (x z : Fin m → Bool) (t e : ℕ) :
    (∃ y, Fits t e x y ∧ Fits t e z y) ↔
      (univ.filter fun i => x i ≠ z i).card ≤ 2*t+e :=
  ⟨fun ⟨_,a,b⟩ => common_bound a b,common_record⟩

/-- Candidate period p must divide n and have a nonconstant Boolean
word explaining all observed positions within the stated budgets. -/
def Explains (n t e : ℕ) (L : Fin m → ℕ) (y : Record m) (p : ℕ) : Prop :=
  if hp : p.Prime then p ∣ n ∧ ∃ u : Fin p → Bool, (∃ i j, u i ≠ u j) ∧
    Fits t e (fun i => u ⟨L i % p, Nat.mod_lt _ hp.pos⟩) y
  else False

instance (n t e : ℕ) (L : Fin m → ℕ) (y : Record m) (p : ℕ) :
    Decidable (Explains n t e L y p) := by
  unfold Explains
  split <;> infer_instance

def Unique (n t e : ℕ) (L : Fin m → ℕ) :=
  ∀ y p q, Explains n t e L y p → Explains n t e L y q → p = q

variable {L : Fin m → ℕ} {y : Record m}

theorem Explains.prime (a : Explains n t e L y p) : p.Prime := by
  by_contra np
  simp [Explains,np] at a

theorem Explains.dvd (a : Explains n t e L y p) : p ∣ n := by
  have hp := a.prime
  rw [Explains,dif_pos hp] at a
  exact a.1

theorem excludes (h : Design n (2*t+e+1) L)
    (a : Explains n t e L y p) (b : Explains n t e L y q) : ¬p < q := by
  intro lt
  have hp := a.prime
  have hq := b.prime
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  rw [Explains,dif_pos hp] at a
  rw [Explains,dif_pos hq] at b
  obtain ⟨pn,u,hu,fu⟩ := a
  obtain ⟨qn,v,hv,fv⟩ := b
  exact Nat.not_succ_le_self _ ((h p q hp pn hq qn lt u v hu hv).trans (common_bound fu fv))

theorem unique_iff_design : Unique n t e L ↔ Design n (2*t+e+1) L := by
  constructor
  · intro un p q _ _ hp pn hq qn lt u v hu hv
    by_contra! bad
    obtain ⟨r,fu,fv⟩ := common_record
      (x := fun i => u (project L p i)) (z := fun i => v (project L q i))
      (t := t) (e := e) (Nat.le_of_lt_succ bad)
    apply lt.ne (un r p q ?_ ?_)
    · rw [Explains,dif_pos hp]
      exact ⟨pn,u,hu,fu⟩
    rw [Explains,dif_pos hq]
    exact ⟨qn,v,hv,fv⟩
  intro h r p q a b
  exact le_antisymm (le_of_not_gt (excludes h b a)) (le_of_not_gt (excludes h a b))

/-- Exhaustive finite decoder for a positive ring size. It rejects a
record with no candidate. With separation every accepted period is unique. -/
def decode (n t e : ℕ) (L : Fin m → ℕ) (y : Record m) : Option ℕ :=
  ((List.range (n+1)).filter fun p => decide (p.Prime ∧ p ∣ n)).find?
    fun p => decide (Explains n t e L y p)

theorem decode_sound (h : decode n t e L y = some p) : Explains n t e L y p := by
  unfold decode at h
  have a := List.find?_some h
  exact of_decide_eq_true a

theorem decode_none (hn : 0 < n) :
    decode n t e L y = none ↔ ∀ p, ¬ Explains n t e L y p := by
  rw [decode,List.find?_eq_none]
  constructor
  · intro h p a
    exact h p (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn a.dvd)),
      decide_eq_true ⟨a.prime,a.dvd⟩⟩)
      (decide_eq_true a)
  exact fun h p _ bad => h p (of_decide_eq_true bad)

def Correct (f : Record m → Option ℕ) (n t e : ℕ) (L : Fin m → ℕ) :=
  ∀ y p, Explains n t e L y p → f y = some p

theorem Correct.unique {f : Record m → Option ℕ} (h : Correct f n t e L) :
    Unique n t e L :=
  fun r _ _ a b => Option.some.inj ((h r _ a).symm.trans (h r _ b))

theorem decode_exact (hn : 0 < n) (h : Design n (2*t+e+1) L) :
    decode n t e L y = some p ↔ Explains n t e L y p := by
  refine ⟨decode_sound,fun a => ?_⟩
  cases eq : decode n t e L y with
  | none => exact False.elim ((decode_none hn).mp eq _ a)
  | some q => exact congrArg some (unique_iff_design.mpr h y q p (decode_sound eq) a)

theorem decode_iff_design (hn : 0 < n) :
    Correct (decode n t e L) n t e L ↔ Design n (2*t+e+1) L :=
  ⟨fun h => unique_iff_design.mp h.unique,fun h _ _ => (decode_exact hn h).mpr⟩

theorem exists_decoder_iff (hn : 0 < n) :
    (∃ f, Correct f n t e L) ↔ Design n (2*t+e+1) L :=
  ⟨fun ⟨_,a⟩ => unique_iff_design.mp a.unique,
   fun h => ⟨_,(decode_iff_design hn).mpr h⟩⟩

/-- Two tours of a six-site ring. The alternating word loses the first
reading and the next bit is flipped. -/
theorem alternating_example :
    decode 6 1 1 (fun i : Fin 12 => i.val % 6)
      (fun i => if i.val = 0 then none else some (i.val == 1 || i.val % 2 == 0)) = some 2 := by
  decide +kernel

/-- The same settings reject an all-zero record. -/
theorem rejected_example :
    decode 6 1 1 (fun i : Fin 12 => i.val % 6) (fun _ => some false) = none := by
  decide +kernel

assert_kernel_only common_bound
assert_kernel_only common_record
assert_kernel_only ambiguity_iff
assert_kernel_only excludes
assert_kernel_only unique_iff_design
assert_kernel_only decode_sound
assert_kernel_only decode_none
assert_kernel_only Correct.unique
assert_kernel_only decode_exact
assert_kernel_only decode_iff_design
assert_kernel_only exists_decoder_iff
assert_kernel_only alternating_example
assert_kernel_only rejected_example

end TetraStereo.Combinatorics.Universal.Recover.Reading.Noise
