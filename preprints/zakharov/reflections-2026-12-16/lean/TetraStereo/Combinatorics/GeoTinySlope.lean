import TetraStereo.Combinatorics.GeoColumnDet

/-!
# Rounding the interpolating plane

Rounding each slope to the nearest integer increases the vertical
width by at most half the horizontal taxicab diameter.
-/
namespace Zakharov.Slice
open Finset

def nearest (A D : ℤ) := (2*A+D)/(2*D)

theorem round_error (A : ℤ) {D : ℤ} (pos : 0 < D) :
    |2*(A-nearest A D*D)| ≤ D := by
  have eq : 2*(A-nearest A D*D) = (2*A+D)%(2*D)-D := by
    unfold nearest
    linear_combination -(Int.emod_add_mul_ediv (2*A+D) (2*D))
  rw [eq,abs_le]
  have lo := Int.emod_nonneg (2*A+D) (show 2*D ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos (2*A+D) (show 0 < 2*D by omega)
  omega

theorem round_bound {D A B x y z : ℤ} (pos : 0 < D)
    (hxy : |x| + |y| ≤ 9)
    (h : |D*z-A*x-B*y| ≤ 7*D) :
    |z - nearest A D*x - nearest B D*y| ≤ 11 := by
  have err (r t : ℤ) : |2*(r-nearest r D*D)*t| ≤ D*|t| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (round_error r pos) (abs_nonneg _)
  have eq : 2*D*(z - nearest A D*x - nearest B D*y) =
      2*(D*z - A*x - B*y) + 2*(A-nearest A D*D)*x + 2*(B-nearest B D*D)*y := by ring
  have two : |2*(D*z - A*x - B*y)| ≤ 2*(7*D) := by
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
    exact mul_le_mul_of_nonneg_left h (by decide)
  have e : |2*D*(z - nearest A D*x - nearest B D*y)| ≤ D*23 := by
    rw [eq]
    have b := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add two (err A x))) (err B y))
    exact b.trans (by linarith only [mul_le_mul_of_nonneg_left hxy pos.le])
  have big : 0 < 2*D := by omega
  rw [abs_mul,abs_of_pos big,mul_comm 2 D,mul_assoc] at e
  have := le_of_mul_le_mul_left e pos
  omega

theorem column_normal {m : ℕ} {b : Fin 3 → Row (Fin m)} (diam : ∀ i j, |b 0 i-b 0 j| + |b 1 i-b 1 j| ≤ 9)
    (o : Fin m) {D A B : ℤ} (pos : 0 < D)
    (gap : ∀ i j, |D*delta b j i 2 - A*delta b j i 0 - B*delta b j i 1| ≤ 7*D) :
    ∃ M : Move, M.ok ∧ (∀ i, M.rows b 0 i = b 0 i ∧ M.rows b 1 i = b 1 i) ∧
      (∀ i, 0 ≤ M.rows b 2 i ∧ M.rows b 2 i ≤ 11) := by
  let T := fun i => b 2 i - nearest A D * b 0 i - nearest B D * b 1 i
  obtain ⟨r,_,least⟩ := exists_min_image univ T ⟨o,mem_univ _⟩
  refine ⟨adjust (nearest A D) (nearest B D) (-T r),adjust_ok _ _ _,?_,?_⟩
  · intro i
    simp [adjust,Move.apply,Move.rows,Fin.sum_univ_succ]
  intro i
  have e := round_bound pos (diam i r) (gap i r)
  have lo := least i (mem_univ _)
  have eq : (adjust (nearest A D) (nearest B D) (-T r)).rows b 2 i = T i - T r := by
    simp [adjust,Move.apply,Move.rows,Fin.sum_univ_succ,T]
    ring
  rw [eq]
  refine ⟨sub_nonneg.mpr lo,?_⟩
  have le := (abs_le.mp e).2
  unfold delta at le
  unfold T
  linear_combination le

assert_kernel_only round_bound
assert_kernel_only column_normal
end Zakharov.Slice
