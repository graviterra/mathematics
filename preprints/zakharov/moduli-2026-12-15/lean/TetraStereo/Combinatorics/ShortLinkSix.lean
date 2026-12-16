import TetraStereo.Combinatorics.ShortLinkMass
import TetraStereo.Combinatorics.ShortLinkCounts

/-!
# A six-label obstruction in a signed link of the ternary five-cube

Fix the last coordinate at +1. The remaining four coordinates give a
semigroup of exact zero sums with generators of lengths nine and ten.
Even moduli also have a two-label obstruction.
-/
namespace Zakharov.Link
open Finset EmptySimplexPacking

def points : Configuration (Fin 6) 5 :=
  ![![0,-1,-1,0,1], ![0,0,1,-1,1], ![1,0,0,1,1],
    ![-1,-1,-1,-1,1], ![-1,-1,1,1,1], ![-1,1,-1,-1,1]]

theorem ternary : Function.Injective points ∧
    ∀ i, (∀ j, (points i j).natAbs ≤ 1) ∧ Odd #{j | points i j ≠ 0} := by
  constructor
  · intro i j; exact (show ∀ i j, points i = points j → i = j by decide +kernel) i j
  · intro i
    have c : ∀ i, (∀ j, (points i j).natAbs ≤ 1) ∧
        (#{j | points i j ≠ 0} = 3 ∨ #{j | points i j ≠ 0} = 5) := by decide +kernel
    refine ⟨(c i).1,?_⟩
    rcases (c i).2 with h|h
    · exact ⟨1,by omega⟩
    · exact ⟨2,by omega⟩

theorem total (w : Fin 6 → ℕ) :
    ∑ i, w i = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem sums (w : Fin 6 → ℕ) (j : Fin 5) :
    ∑ i, (w i : ℤ) * points i j =
      ![(w 2:ℤ)-w 3-w 4-w 5, -(w 0:ℤ)-w 3-w 4+w 5,
        -(w 0:ℤ)+w 1-w 3+w 4-w 5, -(w 1:ℤ)+w 2-w 3+w 4-w 5, (∑ i, w i : ℕ)] j := by
  rw [total]
  fin_cases j <;> simp [Fin.sum_univ_succ,points] <;> ring

theorem zero_iff {n : ℕ} (w : Fin 6 → ℕ) :
    (∑ i, w i • reduce n points i) = 0 ↔
    ∀ j, (n:ℤ) ∣ ∑ i, (w i : ℤ) * points i j := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [sum_apply,reduce,nsmul_eq_mul]

def block (x y : ℕ) : Fin 6 → ℕ :=
  ![x, 2*x+2*y, 3*x+4*y, y, x+y, 2*x+2*y]

theorem block_total (x y : ℕ) : ∑ i, block x y i = 9*x + 10*y := by
  rw [total]
  simp [block]
  omega

theorem block_zero (x y : ℕ) (j : Fin 4) :
    ∑ i, (block x y i : ℤ) * points i j.castSucc = 0 := by
  rw [sums]
  fin_cases j <;> simp [block] <;> ring

theorem zero_lengths (n : ℕ) :
    (∃ w : Fin 6 → ℕ, (∑ i, w i) = n ∧ ∀ j : Fin 4,
      ∑ i, (w i : ℤ) * points i j.castSucc = 0) ↔ Hit n := by
  constructor
  · rintro ⟨w,h,e⟩
    simp only [sums] at e
    exact mass ((total w).symm.trans h) (e 0) (e 1) (e 2) (e 3)
  · rintro ⟨x,y,rfl⟩
    exact ⟨block x y,block_total x y,block_zero x y⟩

theorem fail_hit {n : ℕ} (hn : 0 < n) (h : Hit n) : ¬ Hollow n (reduce n points) := by
  obtain ⟨x,y,rfl⟩ := h
  intro hh
  have z : (∑ i, block x y i • reduce (9*x + 10*y) points i) = 0 := by
    rw [zero_iff]
    intro j
    cases j using Fin.lastCases with
    | cast j => rw [block_zero]; exact dvd_zero _
    | last =>
      rw [sums,block_total]
      exact dvd_refl _
  obtain ⟨i,hi⟩ := (counts_iff hn _).mp hh (block x y) (block_total x y) z
  fin_cases i <;> simp [block] at hi <;> omega

theorem fail_even {n : ℕ} (hn : 0 < n) (h : Even n) : ¬ Hollow n (reduce n points) := by
  obtain ⟨k,rfl⟩ := h
  let w : Fin 6 → ℕ := ![0,0,0,k,k,0]
  have ht : ∑ i, w i = k+k := by simp [total,w]
  have z : (∑ i, w i • reduce (k+k) points i) = 0 := by
    rw [zero_iff]
    intro j
    rw [sums,ht]
    fin_cases j <;> simp [w] <;> exact ⟨-1,by ring⟩
  intro hh
  obtain ⟨i,hi⟩ := (counts_iff hn _).mp hh w ht z
  fin_cases i <;> simp [w] at hi <;> omega

assert_kernel_only ternary
assert_kernel_only zero_lengths
assert_kernel_only fail_even
assert_kernel_only fail_hit
end Zakharov.Link
