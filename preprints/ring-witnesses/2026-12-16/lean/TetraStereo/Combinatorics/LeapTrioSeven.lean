import TetraStereo.Combinatorics.UniversalRecoverPooled
import Mathlib.Data.Finset.Max

/-!
# A period-seven word cannot realize the exceptional second moment modulo five

An extreme parity class of the observation saturates its bound of
15 original up sites plus 20 additions. Every original up site of that
parity survives. Coprimality of 10 and 7 gives three of them in each
class modulo 5. Five such counts with sum 41 cannot have square sum 505.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
open Finset

/-- Search nondecreasing tuples of length k with lower bound b, sum s
and sum of squares z. The least entry cannot exceed the mean. -/
def attainable : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, s, z => decide (s = 0 ∧ z = 0)
  | k+1, b, s, z => (List.range (s/(k+1)+1)).any fun a =>
      decide (b ≤ a ∧ a^2 ≤ z) && attainable k a (s-a) (z-a^2)

/-- The search includes every actual vector, without any assumption on
the order of its coordinates. -/
theorem attainable_of_counts {α : Type} [DecidableEq α] (f : α → ℕ)
    (I : Finset α) {k b : ℕ} (size : I.card = k) (low : ∀ i ∈ I, b ≤ f i) :
    attainable k b (∑ i ∈ I, f i) (∑ i ∈ I, (f i)^2) = true := by
  induction k generalizing I b with
  | zero =>
    rw [card_eq_zero.mp size]
    simp [attainable]
  | succ k ih =>
    obtain ⟨i,hi,least⟩ := exists_min_image I f (card_pos.mp (by omega))
    have h := sum_le_sum (s := I) (fun j hj => least j hj)
    rw [sum_const,nsmul_eq_mul,size] at h
    have m : f i ≤ (∑ j ∈ I, f j) / (k+1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _),Nat.mul_comm]
      exact h
    have s := sum_erase_add I f hi
    have z := sum_erase_add I (fun j => (f j)^2) hi
    rw [attainable,List.any_eq_true]
    refine ⟨f i,List.mem_range.mpr (Nat.lt_succ_of_le m),Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨low i hi,by rw [← z]; exact Nat.le_add_left _ _⟩,?_⟩⟩
    rw [← s,← z,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact ih (I.erase i) (by rw [card_erase_of_mem hi,size,Nat.add_sub_cancel])
      (fun j hj => least j (mem_of_mem_erase hj))

theorem five_counts (f : Fin 5 → ℕ) (low : ∀ i, 3 ≤ f i)
    (total : ∑ i, f i = 41) : ∑ i, (f i)^2 ≠ 505 := by
  intro eq
  have h := attainable_of_counts f univ (k := 5) (by simp) (fun i _ => low i)
  rw [total,eq] at h
  exact (show attainable 5 3 41 505 ≠ true by decide +kernel) h

variable {x : ℕ → Bool} {w : ZMod 210 → Bool}

/-- At most 20 new sites can be up, so 35 up sites of a given parity
force retention of all 15 original ones of that parity. -/
theorem parity_retained (src : PrimeWord 210 7 x) (wt : weight 7 x = 1)
    (loss : Close x w 29) (up : upCount w = 41) {i : Fin 2} (sat : counts w 2 i = 35)
    (j : ZMod 210) (on : Defect.register 210 x j = true) (par : j.val % 2 = i.val) :
    w j = true := by
  let u := Defect.register 210 x
  let A := univ.filter fun k : ZMod 210 => u k = true ∧ k.val % 2 = i.val
  let B := univ.filter fun k : ZMod 210 => w k = true ∧ k.val % 2 = i.val
  let C := univ.filter fun k : ZMod 210 => added u w k = true
  have ca : A.card = 15 := by
    change counts (Defect.register 210 x) 2 i = 15
    rw [counts_coprime (by decide : Nat.Coprime 2 7) (by decide) src.2.1 src.2.2,wt]
  have cc : C.card ≤ 20 := by
    have h := (constraints src.2.1 src.2.2 loss).2.2
    rw [up,wt] at h
    change upCount (added (Defect.register 210 x) w) ≤ 20
    omega
  have sub : B ⊆ A ∪ C := by
    intro k hk
    obtain ⟨_,wk,rk⟩ := mem_filter.mp hk
    cases e : u k
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by simp [added,e,wk]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,rk⟩)
  change B.card = 35 at sat
  have eq : B = A ∪ C :=
    eq_of_subset_of_card_le sub ((card_union_le _ _).trans (by omega))
  have hj : j ∈ B := by
    rw [eq]
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,on,par⟩)
  exact (mem_filter.mp hj).2.1

theorem parity_five_lower (src : PrimeWord 210 7 x) (wt : weight 7 x = 1)
    (loss : Close x w 29) (up : upCount w = 41) {i : Fin 2} (sat : counts w 2 i = 35)
    (a : Fin 5) : 3 ≤ counts w 5 a := by
  have crt : ∀ i : Fin 2, ∀ a : Fin 5, ∃ r : Fin 10,
      r.val % 2 = i.val ∧ r.val % 5 = a.val := by decide +kernel
  obtain ⟨r,even,five⟩ := crt i a
  have c : counts (Defect.register 210 x) 10 r = 3 := by
    rw [counts_coprime (by decide : Nat.Coprime 10 7) (by decide) src.2.1 src.2.2,wt]
  rw [← c]
  apply card_le_card
  intro j hj
  obtain ⟨_,on,res⟩ := mem_filter.mp hj
  have e : j.val % 2 = i.val := by
    rw [← Nat.mod_mod_of_dvd j.val (by decide : 2 ∣ 10),res,even]
  refine mem_filter.mpr ⟨mem_univ _,parity_retained src wt loss up sat j on e,?_⟩
  rw [← Nat.mod_mod_of_dvd j.val (by decide : 5 ∣ 10),res,five]

theorem seven_ne_505 (src : PrimeWord 210 7 x) (wt : weight 7 x = 1)
    (loss : Close x w 29) (up : upCount w = 41)
    (parity : counts w 2 0 = 35 ∨ counts w 2 1 = 35) : mom w 5 ≠ 505 := by
  apply five_counts (counts w 5) _ ((sum_counts w (by decide : 5 ∣ 210)).trans up)
  rcases parity with h|h <;> exact parity_five_lower src wt loss up h

assert_kernel_only attainable_of_counts
assert_kernel_only five_counts
assert_kernel_only parity_retained
assert_kernel_only parity_five_lower
assert_kernel_only seven_ne_505

end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
