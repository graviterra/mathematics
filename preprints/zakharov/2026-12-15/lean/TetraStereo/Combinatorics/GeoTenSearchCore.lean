import TetraStereo.KernelOnly
import Mathlib.Data.Nat.Basic

/-! Bit counting for an independence certificate. A block is a set
of vertices whose simultaneous inclusion is forbidden. -/
namespace Zakharov.Ten

def Count (n s : ℕ) := ((List.range n).filter s.testBit).length

def remove (u d : ℕ) := u ^^^ (u &&& d)

theorem test_remove (u d i : ℕ) :
    (remove u d).testBit i = (u.testBit i && !d.testBit i) := by
  simp only [remove,Nat.testBit_xor,Nat.testBit_and]
  cases u.testBit i <;> cases d.testBit i <;> rfl

theorem count_and (n s u : ℕ) : Count n (s &&& u) ≤ Count n u := by
  unfold Count
  rw [show (s &&& u).testBit = (fun i => s.testBit i && u.testBit i) by
    funext i; rw [Nat.testBit_and], ← List.filter_filter]
  exact List.length_filter_le _ _

theorem count_remove (n s u d : ℕ) :
    Count n (s &&& u) ≤ Count n (s &&& remove u d) + Count n (s &&& d) := by
  unfold Count
  induction List.range n with
  | nil => simp
  | cons i l ih =>
    simp only [List.filter_cons, test_remove, Nat.testBit_and]
    cases s.testBit i <;> cases u.testBit i <;> cases d.testBit i <;> simp <;> omega

def Included (a s : ℕ) := ∀ i, a.testBit i = true → s.testBit i = true

theorem strict {s a e n : ℕ} (ha : Included a s) (he : e < 2^n)
    (bad : s &&& e ≠ e) :
    Count n (s &&& remove e a) < Count n (remove e a) := by
  let d := remove e a
  have miss : ∃ i < n, d.testBit i = true ∧ s.testBit i = false := by
    apply Classical.byContradiction
    intro h
    apply bad
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hv : e.testBit i with
    | false => exact Bool.and_false _
    | true =>
      have hi : i < n := by
        apply Nat.lt_of_not_ge
        intro hi
        have eq := Nat.testBit_lt_two_pow (lt_of_lt_of_le he
          (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
        rw [hv] at eq
        contradiction
      cases hm : a.testBit i with
      | true => rw [ha i hm];rfl
      | false =>
        have hd : d.testBit i = true := by simp [d,test_remove,hv,hm]
        cases hs : s.testBit i with
        | false => exact (h ⟨i,hi,hd,hs⟩).elim
        | true => rfl
  obtain ⟨i,hi,hd,hs⟩ := miss
  change Count n (s &&& d) < Count n d
  unfold Count
  rw [show (s &&& d).testBit = (fun i => s.testBit i && d.testBit i) by
    funext i; rw [Nat.testBit_and], ← List.filter_filter]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hd⟩,by simp [hs]⟩

theorem add_bit {a s i : ℕ} (h : Included a s) (hi : s.testBit i = true) :
    Included (a ||| 2^i) s := by
  intro j hj
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hj
  rcases hj with hj|rfl
  · exact h j hj
  · exact hi

theorem drop_bit (u : ℕ) {s i : ℕ} (hi : s.testBit i = false) :
    s &&& remove u (2^i) = s &&& u := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : i = j
  · subst j; simp [Nat.testBit_and,hi]
  simp [Nat.testBit_and,test_remove,e]

theorem full_bits {s n : ℕ} (h : s < 2^n) : s &&& (2^n-1) = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · simp [hi]
  have eq := Nat.testBit_lt_two_pow (lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)))
  simp [eq]

assert_kernel_only strict
end Zakharov.Ten
