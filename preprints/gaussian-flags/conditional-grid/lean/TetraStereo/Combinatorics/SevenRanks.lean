import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! The integer optimization for the seven planes. The representation
of feasible profiles by actual frames is proved in FourBits.md. -/
namespace Graviterra.SevenRanks

def feasible (k : ℕ) (d : Fin 7 → ℕ) :=
  ∀ i, d i ≤ k ∧ k + d i ≤ ∑ j, d j

def peak (k : ℕ) := (k+5)/6

theorem lower {k : ℕ} {d : Fin 7 → ℕ} (h : feasible k d) :
    k + peak k ≤ ∑ j, d j ∧ ∃ i, peak k ≤ d i := by
  have a : ∃ i, peak k ≤ d i := by
    by_contra! p
    have t := (h 0).2
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero] at t
    change k + d 0 ≤ d 0 + (d 1 + (d 2 + (d 3 + (d 4 + (d 5 + d 6))))) at t
    unfold peak at p
    have p1 := p 1
    have p2 := p 2
    have p3 := p 3
    have p4 := p 4
    have p5 := p 5
    have p6 := p 6
    omega
  refine ⟨?_,a⟩
  obtain ⟨i,hi⟩ := a
  exact (Nat.add_le_add_left hi k).trans (h i).2

def profile (k : ℕ) (i : Fin 7) :=
  if i.val < 6*peak k-k then peak k-1 else peak k

lemma total (k : ℕ) : ∑ i, profile k i = k + peak k := by
  let m := peak k
  let t := 6*m-k
  have tmax : t ≤ 5 := by unfold t m peak; omega
  have b : k + t = 6*m := by unfold t m peak; omega
  change (∑ i : Fin 7, if i.val < t then m-1 else m) = k + m
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  generalize t = u at tmax b ⊢
  interval_cases u <;> norm_num <;> omega

theorem optimal (k : ℕ) : feasible k (profile k) ∧
    (∑ i, profile k i) = k + peak k ∧ ∀ i, profile k i ≤ peak k := by
  have b : ∀ i, profile k i ≤ peak k := by
    intro i
    unfold profile
    split <;> omega
  refine ⟨?_, total k, b⟩
  intro i
  rw [total]
  have small : peak k ≤ k := by unfold peak; omega
  exact ⟨(b i).trans small,Nat.add_le_add_left (b i) k⟩

end Graviterra.SevenRanks
#print axioms Graviterra.SevenRanks.lower
#print axioms Graviterra.SevenRanks.total
#print axioms Graviterra.SevenRanks.optimal
