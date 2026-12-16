import TetraStereo.Combinatorics.UniversalRecoverSchedules
import TetraStereo.Combinatorics.UniversalRecoverDistanceErase
import Mathlib.Data.Fintype.Pi

/-! # Executable list decoder and an exact test for its universal correctness -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Reading
open Finset Sparse

variable {m p q n s d : ℕ}

/-- The set of all compatible labels. An empty list signals model failure.
Known erasures E can be filled arbitrarily in z. -/
def accepts (L : Fin m → ℕ) (e : ℕ) (E : Finset (Fin m)) (z : Fin m → Bool)
    (p : ℕ) [NeZero p] : Bool :=
  decide (∃ u : Fin p → Bool, (∃ i j, u i ≠ u j) ∧
    mismatchOn (univ \ E) (u ∘ project L p) z ≤ e)

def labels (n : ℕ) (L : Fin m → ℕ) (e : ℕ) (E : Finset (Fin m)) (z : Fin m → Bool) :=
  (range (n+1)).filter fun p =>
    if h : p = 0 then false else
      letI : NeZero p := ⟨h⟩
      decide (p.Prime ∧ p ∣ n) && accepts L e E z p

variable {L : Fin m → ℕ} {e : ℕ} {E : Finset (Fin m)} {z : Fin m → Bool}

theorem label_prime (h : p ∈ labels n L e E z) : p.Prime ∧ p ∣ n := by
  obtain ⟨_,r⟩ := mem_filter.mp h
  split at r
  · contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at r
  exact r.1

theorem label_iff [NeZero p] (hn : 0 < n) (hp : p.Prime) (pn : p ∣ n) :
    p ∈ labels n L e E z ↔ ∃ u : Fin p → Bool, (∃ i j, u i ≠ u j) ∧
      mismatchOn (univ \ E) (u ∘ project L p) z ≤ e := by
  have h := Nat.lt_succ_of_le (Nat.le_of_dvd hn pn)
  simp [labels,h,hp.ne_zero,hp,pn,accepts]

/-- A design guarantees unique output against the specified corruption model
exactly when its minimum admissible cut clears the error budget. -/
theorem correct_iff (hn : 0 < n) :
    (∀ (E : Finset (Fin m)) (z : Fin m → Bool), E.card ≤ s →
      (labels n L e E z).card ≤ 1) ↔ Design n (2*e+s+1) L := by
  constructor
  · intro unique p q _ _ hp pn hq qn lt
    apply (decodes_iff _ _ _ _).mp
    rintro u v hu hv ⟨E,_,size,z,a,b⟩
    exact lt.ne (card_le_one.mp (unique E z size) p ((label_iff hn hp pn).mpr ⟨u,hu,a⟩) q
      ((label_iff hn hq qn).mpr ⟨v,hv,b⟩))
  intro design E z size
  have no {i j} (a : i ∈ labels n L e E z) (b : j ∈ labels n L e E z) (lt : i < j) : False := by
    obtain ⟨hi,di⟩ := label_prime a
    obtain ⟨hj,dj⟩ := label_prime b
    letI : NeZero i := ⟨hi.ne_zero⟩
    letI : NeZero j := ⟨hj.ne_zero⟩
    obtain ⟨u,hu,l⟩ := (label_iff hn hi di).mp a
    obtain ⟨v,hv,r⟩ := (label_iff hn hj dj).mp b
    exact (decodes_iff _ _ _ _).mpr (design i j hi di hj dj lt) u v hu hv
      ⟨E,subset_univ _,size,z,l,r⟩
  apply card_le_one.mpr
  intro i a j b
  exact le_antisymm (le_of_not_gt (no b a)) (le_of_not_gt (no a b))

theorem recover [NeZero p] (hn : 0 < n) (hp : p.Prime) (pn : p ∣ n)
    (design : Design n (2*e+s+1) L) (size : E.card ≤ s)
    (u : Fin p → Bool) (hu : ∃ i j, u i ≠ u j)
    (close : mismatchOn (univ \ E) (u ∘ project L p) z ≤ e) :
    labels n L e E z = {p} := by
  have a := (label_iff hn hp pn).mpr ⟨u,hu,close⟩
  have h := (correct_iff hn).mpr design E z size
  ext i
  rw [mem_singleton]
  exact ⟨fun b => card_le_one.mp h i b p a, fun eq => eq.symm ▸ a⟩

assert_kernel_only label_prime
assert_kernel_only label_iff
assert_kernel_only correct_iff
assert_kernel_only recover
end Reading
end TetraStereo.Combinatorics.Universal.Recover
