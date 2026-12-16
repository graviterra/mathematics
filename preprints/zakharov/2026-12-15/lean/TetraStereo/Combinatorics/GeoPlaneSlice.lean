import TetraStereo.Combinatorics.GeoPlaneCone

/-!
# Horizontal slices of hollow triangles

A horizontal segment of lattice length at least two and a site at height
at least two force both lengths to equal two. The apex then has even
abscissa. The only integer division is to select an interior candidate.
-/
namespace Zakharov.Family.Plane
open Finset
open scoped Classical
variable {n : ℕ} {x y : Fin n → ℤ} {i j k : Fin n}

private theorem intercept (i k : Fin n) (h : y i = 0) (g : 2 ≤ y k) (r : ℤ) :
    Cone x y r 1 (((y k:ℝ)-1) * ((x i:ℝ)-r) + ((x k:ℝ)-r)) 0 := by
  have hk : (2:ℝ) ≤ y k := by exact_mod_cast g
  have e := ((site x y r 1 i).scale (show 0 ≤ (y k:ℝ) - 1 by linarith)).add (site x y r 1 k)
  rw [show ((y k:ℝ)-1) * ((y i:ℝ)-(1:ℤ)) + ((y k:ℝ)-(1:ℤ)) = 0 by simp [h]] at e
  exact e

theorem empty_slice (h : Hollow x y)
    (hi : x i = 0) (hiy : y i = 0) (hjy : y j = 0)
    (hk : 2 ≤ y k) (r : ℤ) (hl : 0 < y k * r - x k) :
    x j * (y k - 1) ≤ y k * r - x k := by
  letI : Nonempty (Fin n) := ⟨i⟩
  by_contra! hr
  have u := intercept (x:=x) i k hiy hk r
  have v := intercept (x:=x) j k hjy hk r
  have hl' : 0 < (y k:ℝ) * r - x k := by exact_mod_cast hl
  have hr' : (y k:ℝ) * r - x k < (x j:ℝ)*((y k:ℝ)-1) := by exact_mod_cast hr
  have hk' : (2:ℝ) ≤ y k := by exact_mod_cast hk
  exact h.block (Cone.full
    (u.all_x (by rw [hi,Int.cast_zero]; linarith) v (by linarith))
    (site _ _ _ _ i) (by simp [hiy]) (site _ _ _ _ k) (by rw [Int.cast_one]; linarith))

theorem short (h : Hollow x y)
    (hi : x i = 0) (hiy : y i = 0) (hj : 2 ≤ x j) (hjy : y j = 0)
    (hk : 2 ≤ y k) : x j = 2 ∧ y k = 2 ∧ ∃ q : ℤ, x k = 2*q := by
  have hp : 0 < y k := by omega
  have hdiv : y k * (x k / y k + 1) - x k = y k - (x k % y k) := by
    rw [Int.emod_def]
    ring
  have hm := Int.emod_lt_of_pos (x k) hp
  have hm' := Int.emod_nonneg (x k) hp.ne'
  have le := empty_slice h hi hiy hjy hk (x k / y k + 1) (by omega)
  rw [hdiv] at le
  have small : y k = 2 := by nlinarith
  rw [small] at le
  rw [small] at hm'
  exact ⟨by omega,small,x k / 2,by omega⟩

assert_kernel_only empty_slice
assert_kernel_only short
end Zakharov.Family.Plane
