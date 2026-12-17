import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! The finite count obstruction for sixteen common events.

For one outcome let J indicate the full-information event. Let N count
which of the fifteen parity events occur. The four statistics are
P(J = 1), E(N)/15, E(N(N-1))/210 and E(JN)/15. Conditional on J and N,
taking a uniform N-element subset realizes these averages as common
singleton and pair probabilities. Here we formalize the count-law
inequalities and give count laws attaining each bound. -/

noncomputable section
namespace Graviterra.Atom

open Finset

structure Law where
  size : ℕ
  w : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : (∑ i ∈ range size, w i) = 1
  bit : ℕ → Bool
  count : ℕ → ℕ
  cap : ∀ i, count i ≤ 15

def hit (b : Bool) : ℝ := if b then 1 else 0
def oneStat (n : ℕ) : ℝ := (n : ℝ) / 15
def pairStat (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 210

def Law.full (L : Law) := ∑ i ∈ range L.size, L.w i * hit (L.bit i)
def Law.one (L : Law) := ∑ i ∈ range L.size, L.w i * oneStat (L.count i)
def Law.pair (L : Law) := ∑ i ∈ range L.size, L.w i * pairStat (L.count i)
def Law.cross (L : Law) :=
  ∑ i ∈ range L.size, L.w i * (hit (L.bit i) * oneStat (L.count i))

private theorem consecutive (n k : ℕ) :
    0 ≤ ((n : ℝ) - k) * ((n : ℝ) - k - 1) := by
  rcases le_or_gt n k with h|h
  · have h' : (n : ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n from h)
    exact mul_nonneg (by linarith) (by linarith)

theorem pointwise (b : Bool) (n : ℕ) :
    0 ≤ 30 + 60 * hit b - 150 * oneStat n + 210 * pairStat n -
      120 * (hit b * oneStat n) := by
  cases b
  · have h := consecutive n 5
    norm_num [hit, oneStat, pairStat] at h ⊢
    linarith only [h]
  · have h := consecutive n 9
    norm_num [hit, oneStat, pairStat] at h ⊢
    linarith only [h]

theorem count_inequality (L : Law) :
    0 ≤ 30 + 60 * L.full - 150 * L.one + 210 * L.pair - 120 * L.cross := by
  calc
    (0 : ℝ) ≤ ∑ i ∈ range L.size, L.w i *
        (30 + 60 * hit (L.bit i) - 150 * oneStat (L.count i) +
          210 * pairStat (L.count i) - 120 * (hit (L.bit i) * oneStat (L.count i))) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (L.nonneg i) (pointwise _ _))
    _ = 30 * (∑ i ∈ range L.size, L.w i) + 60 * L.full - 150 * L.one +
        210 * L.pair - 120 * L.cross := by
      unfold Law.full Law.one Law.pair Law.cross
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [L.total, mul_one]

def Within (L : Law) (ε : ℝ) : Prop :=
  (1/2 - ε ≤ L.full ∧ L.full ≤ 1/2 + ε) ∧
  (1/2 - ε ≤ L.one ∧ L.one ≤ 1/2 + ε) ∧
  (1/4 - ε ≤ L.pair ∧ L.pair ≤ 1/4 + ε) ∧
  (1/3 - ε ≤ L.cross ∧ L.cross ≤ 1/3 + ε)

theorem lower_bound {L : Law} {ε : ℝ} (h : Within L ε) : 1/216 ≤ ε := by
  obtain ⟨⟨_, f⟩, ⟨s, _⟩, ⟨_, p⟩, c, _⟩ := h
  linarith [count_inequality L]

theorem exact_singles {L : Law} {ε : ℝ} (h : Within L ε)
    (f : L.full = 1/2) (s : L.one = 1/2) : 1/132 ≤ ε := by
  obtain ⟨_, _, ⟨_, p⟩, c, _⟩ := h
  linarith [count_inequality L]

theorem exact_pairs {L : Law} {ε : ℝ} (h : Within L ε)
    (f : L.full = 1/2) (s : L.one = 1/2) (p : L.pair = 1/4) : 1/48 ≤ ε := by
  obtain ⟨_, _, _, c, _⟩ := h
  linarith [count_inequality L]

private def row (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : a + b + c + d = 1) : Law where
  size := 4
  w := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  nonneg := by intro i; split_ifs <;> assumption
  total := by norm_num [Finset.sum_range_succ]; exact hs
  bit := fun i => decide (2 ≤ i)
  count := fun i => if i = 0 then 5 else if i = 1 then 6 else if i = 2 then 9 else 10
  cap := by intro i; split_ifs <;> decide

theorem attained : ∃ L : Law, Within L (1/216) := by
  refine ⟨row (102/216) (5/216) (25/216) (84/216) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  norm_num [Within, Law.full, Law.one, Law.pair, Law.cross, row, hit,
    oneStat, pairStat, Finset.sum_range_succ]

theorem attained_singles :
    ∃ L : Law, Within L (1/132) ∧ L.full = 1/2 ∧ L.one = 1/2 := by
  refine ⟨row (17/44) (5/44) (5/44) (17/44) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  norm_num [Within, Law.full, Law.one, Law.pair, Law.cross, row, hit,
    oneStat, pairStat, Finset.sum_range_succ]

theorem attained_pairs :
    ∃ L : Law, Within L (1/48) ∧ L.full = 1/2 ∧ L.one = 1/2 ∧ L.pair = 1/4 := by
  refine ⟨row (3/16) (5/16) (5/16) (3/16) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  norm_num [Within, Law.full, Law.one, Law.pair, Law.cross, row, hit,
    oneStat, pairStat, Finset.sum_range_succ]

end Graviterra.Atom

#print axioms Graviterra.Atom.lower_bound
#print axioms Graviterra.Atom.exact_singles
#print axioms Graviterra.Atom.exact_pairs
#print axioms Graviterra.Atom.attained
#print axioms Graviterra.Atom.attained_singles
#print axioms Graviterra.Atom.attained_pairs
