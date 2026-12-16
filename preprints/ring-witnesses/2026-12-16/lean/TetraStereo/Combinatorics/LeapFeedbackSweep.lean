import TetraStereo.Combinatorics.LeapFeedbackProbe
import TetraStereo.Combinatorics.UniversalRecoverStride
import Mathlib.Order.Interval.Finset.Nat

/-! # A sweep at the largest candidate period

The initial queries are 0, q, 2q, … . A constant prefix of length j
excludes all periods at most j. A first disagreement excludes q as well
and makes the remaining candidates accessible to arbitrary binary probes.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback

open Tree Finset

variable {n p q r j : ℕ} {S : Finset ℕ} {x : ℕ → Bool}

/-- The hypotheses explicitly specify the two largest members of the candidate family. -/
structure TopTwo (n : ℕ) (S : Finset ℕ) (p q : ℕ) : Prop where
  sub : S ⊆ n.primeFactors
  left : p ∈ S
  right : q ∈ S
  lt : p < q
  bound : ∀ r ∈ S, r ≠ q → r ≤ p

namespace TopTwo

variable (h : TopTwo n S p q)
include h

theorem positive : 0 < n := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (h.sub h.left)).2.2

theorem first : p.Prime := Nat.prime_of_mem_primeFactors (h.sub h.left)

theorem last : q.Prime := Nat.prime_of_mem_primeFactors (h.sub h.right)

theorem coprime (hr : r ∈ S) (ne : r ≠ q) : r.Coprime q :=
  (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (h.sub hr)) h.last).mpr ne

theorem site (lt : j < p) : j*q < n := by
  have dv := (h.coprime h.left h.lt.ne).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors (h.sub h.left)) (Nat.dvd_of_mem_primeFactors (h.sub h.right))
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt h.last.pos) (Nat.le_of_dvd h.positive dv)

end TopTwo

theorem constant_impossible (w : Word r x) (c : Bool) (same : ∀ i < r, x i = c) : False := by
  cases c
  · obtain ⟨i,hi⟩ := card_pos.mp w.2.1
    obtain ⟨a,b⟩ := mem_filter.mp hi
    rw [same i (mem_range.mp a)] at b
    contradiction
  have z : weight r x = r := by
    rw [weight,filter_true_of_mem (fun i hi => same i (mem_range.mp hi)),card_range]
  exact w.2.2.ne z

/-- A constant prefix cannot have traversed a mixed coprime block. -/
theorem still_possible (w : Word r x) (co : r.Coprime q) {c : Bool}
    (same : ∀ i < j, x (i*q) = c) : j < r := by
  by_contra! le
  haveI : NeZero r := ⟨by have := w.large;omega⟩
  apply constant_impossible w c
  intro i hi
  obtain ⟨a,eq⟩ := Reading.onto co (⟨i,hi⟩ : Fin r)
  have res : (a.val*q) % r = i := by
    rw [Nat.mul_comm]
    exact congrArg Fin.val eq
  exact (congrArg x res.symm).trans ((w.1 (a.val*q)).symm.trans
    (same a.val (a.isLt.trans_le le)))

def remaining (S : Finset ℕ) (j p : ℕ) := S.filter fun r => j < r ∧ r ≤ p

theorem remaining_card (S : Finset ℕ) (j p : ℕ) : (remaining S j p).card ≤ p - j := by
  have sub : remaining S j p ⊆ Ioc j p := fun _ h => mem_Ioc.mpr (mem_filter.mp h).2
  simpa [Nat.card_Ioc] using card_le_card sub

theorem first_difference (h : TopTwo n S p q) (hr : r ∈ S) (w : Word r x)
    {c : Bool} (ref : x 0 = c) (same : ∀ i < j, x (i*q) = c) (diff : x (j*q) ≠ c) :
    r ∈ remaining S j p := by
  have ne : r ≠ q := by
    rintro rfl
    exact diff (by rw [w.1 (j*r),Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _),ref])
  exact mem_filter.mpr ⟨hr,still_possible w (h.coprime hr ne) same,h.bound r hr ne⟩

theorem finish (h : TopTwo n S p q) (hr : r ∈ S) (w : Word r x)
    {c : Bool} (same : ∀ i < p, x (i*q) = c) : r = q := by
  by_contra ne
  exact (not_lt.mpr (h.bound r hr ne)) (still_possible w (h.coprime hr ne) same)

/-- Witness for the continuation after j agreeing reads. Budget counts only
future queries. At the first disagreement use the balanced CRT subtree. -/
theorem continuation (h : TopTwo n S p q) (c : Bool) (hj : j ≤ p) :
    ∃ t, InRange n t ∧ depth t ≤ p-j ∧
      ∀ r ∈ S, ∀ x : ℕ → Bool, Word r x → x 0 = c →
        (∀ i < j, x (i*q) = c) → readout x t = r := by
  induction hj using Nat.decreasingInduction with
  | self =>
    exact ⟨leaf q,trivial,by simp [depth],fun _ hr _ w _ same => (finish h hr w same).symm⟩
  | of_succ j lt ih =>
    obtain ⟨a,ra,da,ca⟩ := ih
    have sub : remaining S j p ⊆ n.primeFactors := (filter_subset _ _).trans h.sub
    have size : (remaining S j p).card ≤ 2^(p-j-1) := by
      have := remaining_card S j p
      have := Nat.lt_two_pow_self (n := p-j-1)
      omega
    obtain ⟨b,rb,db,cb⟩ := after_contrast h.positive sub 0 (j*q) c size
    refine ⟨compareAt (j*q) c a b,compare_range (h.site lt) c ra rb,?_,?_⟩
    · rw [compare_depth]
      omega
    intro r hr x w ref same
    rw [compare_read]
    by_cases z : x (j*q) = c
    · rw [if_pos z]
      apply ca r hr x w ref
      intro i hi
      rcases (show i ≤ j by omega).eq_or_lt with eq|s
      · exact eq.symm ▸ z
      exact same i s
    rw [if_neg z]
    exact cb r (first_difference h hr w ref same z) x w ref z

theorem sweep (h : TopTwo n S p q) :
    ∃ t, legal n [] t = true ∧ depth t ≤ p ∧
      ∀ r ∈ S, ∀ x : ℕ → Bool, Word r x → readout x t = r := by
  have pos := h.first.one_lt
  obtain ⟨a,ra,da,ca⟩ := continuation h false (by omega : 1 ≤ p)
  obtain ⟨b,rb,db,cb⟩ := continuation h true (by omega : 1 ≤ p)
  have valid : InRange n (ask 0 a b) := ⟨h.positive,ra,rb⟩
  obtain ⟨t,l,d,eq⟩ := prune valid
  refine ⟨t,l,d.trans (by rw [depth];omega),?_⟩
  intro r hr x w
  rw [eq,readout]
  cases z : x 0
  · exact ca r hr x w z (fun i hi => by rw [show i = 0 by omega,zero_mul,z])
  exact cb r hr x w z (fun i hi => by rw [show i = 0 by omega,zero_mul,z])

assert_kernel_only TopTwo.site
assert_kernel_only still_possible
assert_kernel_only remaining_card
assert_kernel_only first_difference
assert_kernel_only finish
assert_kernel_only continuation
assert_kernel_only sweep

end TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback
