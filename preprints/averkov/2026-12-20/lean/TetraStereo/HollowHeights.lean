import TetraStereo.HollowBox

/-! A hollow interval with length a weighted mean of positive integral
heights forces each active height to equal one. -/
namespace Hollow.Heights
open Finset

theorem length_le {l r : ℝ} (h : ∀ k : ℤ, l < k → (k : ℝ) < r → False) :
    r - l ≤ 1 := by
  by_contra! hh
  have hl : l < (↑(⌊l⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one l
  apply h _ hl
  push_cast
  linarith [Int.floor_le l]

theorem active_one {m : ℕ} {w : ℕ → ℝ} (hw : ∀ i < m, 0 < w i)
    (norm : ∑ i ∈ range m, w i = 1) {t : ℕ → ℤ} (pos : ∀ i < m, 0 < t i)
    {l r : ℝ} (hollow : ∀ k : ℤ, l < k → (k : ℝ) < r → False)
    (eq : r - l = ∑ i ∈ range m, w i * (t i : ℝ)) :
    ∀ i < m, t i = 1 := by
  intro i hi
  by_contra h
  have low := pos i hi
  have gt : (1 : ℝ) < t i := by exact_mod_cast (show (1 : ℤ) < t i by omega)
  have large : ∑ j ∈ range m, w j < ∑ j ∈ range m, w j * (t j : ℝ) := by
    refine sum_lt_sum (fun j hj => ?_) ⟨i,mem_range.mpr hi,?_⟩
    · have pj := pos j (mem_range.mp hj)
      exact le_mul_of_one_le_right (hw j (mem_range.mp hj)).le
        (by exact_mod_cast (show (1 : ℤ) ≤ t j by omega))
    · simpa only [mul_one] using mul_lt_mul_of_pos_left gt (hw i hi)
  rw [norm, ← eq] at large
  exact (length_le hollow).not_gt large

/-- The interval over any point with positive barycentric coordinates.
The height at index zero corresponds to the distinguished facet. -/
def Fibres (u N : ℕ) (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ → ℤ, let t := 1 - (u : ℤ) * ∑ i ∈ range n, z i
    0 < t → (∀ i < n, 0 < (a i : ℤ) * t + (u : ℤ) * N * z i) →
    ∃ (m : ℕ) (w : ℕ → ℝ) (T : ℕ → ℤ) (l r : ℝ), 0 < m ∧
      (∀ i < m, 0 < w i) ∧ (∑ i ∈ range m, w i = 1) ∧
      (∀ i < m, 0 < T i) ∧ T 0 = t ∧
      (∀ k : ℤ, l < k → (k : ℝ) < r → False) ∧
      r - l = ∑ i ∈ range m, w i * (T i : ℝ)

variable {u N n : ℕ} {a : ℕ → ℕ}

theorem unique (hu : 0 < u) (total : 1 + ∑ i ∈ range n, a i = N)
    (F : Fibres u N a n) : Box.Unique u N a n := by
  intro z t ht hz
  obtain ⟨m,w,T,l,r,hm,hw,norm,hT,first,empty,eq⟩ := F z ht hz
  have one : t = 1 := first.symm.trans (active_one hw norm hT empty eq 0 hm)
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have zero : ∑ i ∈ range n, z i = 0 := by
    unfold t at one
    exact (mul_eq_zero.mp (show (u : ℤ) * ∑ i ∈ range n, z i = 0 by linarith)).resolve_left hu'.ne'
  have nonneg : ∀ i ∈ range n, 0 ≤ z i := by
    intro i hi
    have ha : a i ≤ ∑ j ∈ range n, a j :=
      single_le_sum (f := a) (fun j _ => Nat.zero_le _) hi
    have ai : (a i : ℤ) < N := by exact_mod_cast (show a i < N by omega)
    have un : (N : ℤ) ≤ (u : ℤ) * N :=
      le_mul_of_one_le_left (by positivity) (by omega)
    have hp := hz i (mem_range.mp hi)
    rw [one] at hp
    by_contra! neg
    have bad := mul_le_mul_of_nonneg_left (show z i ≤ -1 by omega)
      (show 0 ≤ (u : ℤ) * N by positivity)
    linarith
  intro i hi
  have le := single_le_sum nonneg (mem_range.mpr hi)
  exact le_antisymm (le.trans_eq zero) (nonneg i (mem_range.mpr hi))

theorem rigidity (hu : 0 < u) (pos : ∀ i < n, 0 < a i)
    (sorted : ∀ i, i+1 < n → a (i+1) ≤ a i)
    (total : 1 + ∑ i ∈ range n, a i = N) (F : Fibres u N a n)
    (sharp : u * N = f u n) : ∀ i < n, a i * (f u i + 1) = f u n :=
  (Box.rigidity hu pos sorted total (unique hu total F)).2 sharp

end Hollow.Heights

assert_kernel_only Hollow.Heights.length_le
assert_kernel_only Hollow.Heights.active_one
assert_kernel_only Hollow.Heights.unique
assert_kernel_only Hollow.Heights.rigidity
#print axioms Hollow.Heights.rigidity
