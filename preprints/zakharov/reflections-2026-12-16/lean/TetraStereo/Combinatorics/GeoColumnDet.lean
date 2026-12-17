import TetraStereo.Combinatorics.GeoColumnPlane

/-!
# Determinants and a vertical shear

A nonzero two-by-two minor gives a reference plane. Removing its two
slopes rounded down to integers leaves an invertible integral shear.
-/
namespace Zakharov.Slice
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

def delta (b : Fin 3 → Row (Fin m)) (o i : Fin m) (l : Fin 3) := b l i - b l o

def minor (b : Fin 3 → Row (Fin m)) (o i j : Fin m) :=
  delta b o i 0 * delta b o j 1 - delta b o i 1 * delta b o j 0

theorem triangle_basis (hf : Full b) (o : Fin m) : ∃ i j, minor b o i j ≠ 0 := by
  have x : ∃ i, b 0 i ≠ b 0 o := by
    by_contra! e
    have := (hf (-(b 0 o)) ![1,0,0] (fun i => by simp [Fin.sum_univ_succ,e i])).2 0
    contradiction
  obtain ⟨i,hi⟩ := x
  by_contra! deg
  have rel := hf (delta b o i 1*b 0 o - delta b o i 0*b 1 o)
    ![-delta b o i 1,delta b o i 0,0] (by
      intro j
      simp [Fin.sum_univ_succ,delta]
      have eq := deg i j
      unfold minor delta at eq
      linear_combination eq)
  exact hi (sub_eq_zero.mp (show b 0 i - b 0 o = 0 from rel.2 1))

theorem delta_abs (hb : InPlane b) (o i : Fin m) (l : Fin 3) (hl : l ≠ 2) :
    |delta b o i l| ≤ 6 := by
  have h := hb i
  have g := hb o
  rw [abs_le]
  unfold delta
  rcases (show l=0 ∨ l=1 by omega) with rfl|rfl <;> omega

theorem minor_abs (hb : InPlane b) (o i j : Fin m) : |minor b o i j| ≤ 72 := by
  have h (l k : Fin 3) (hl : l ≠ 2) (hk : k ≠ 2) :
      |delta b o i l * delta b o j k| ≤ 36 := by
    rw [abs_mul]
    exact mul_le_mul (delta_abs hb o i l hl) (delta_abs hb o j k hk) (abs_nonneg _) (by decide)
  have a := h 0 1 (by decide) (by decide)
  have c := h 1 0 (by decide) (by decide)
  unfold minor
  exact (abs_sub _ _).trans (add_le_add a c)

def adjust (u v c : ℤ) : Move where
  a := ![![1,0,0],![0,1,0],![-u,-v,1]]
  t := ![0,0,c]
  v := ![![1,0,0],![0,1,0],![u,v,1]]

theorem adjust_ok (u v c : ℤ) : (adjust u v c).ok := by
  simp only [Move.ok,Bool.and_eq_true,decide_eq_true_eq]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [adjust,Fin.sum_univ_succ]

theorem residue_bound {D A B x y z : ℤ} (ne : D ≠ 0) (cap : |D| ≤ 72)
    (hx : |x| ≤ 6) (hy : |y| ≤ 6)
    (h : |D*z-A*x-B*y| ≤ 186624) :
    |z - (A/D)*x - (B/D)*y| ≤ 187488 := by
  have err (r t : ℤ) (ht : |t| ≤ 6) : |r%D*t| ≤ 432 := by
    rw [abs_mul,abs_of_nonneg (Int.emod_nonneg r ne)]
    exact mul_le_mul (le_trans (Int.emod_lt_abs r ne).le cap) ht (abs_nonneg _) (by decide)
  have eq : D*(z - (A/D)*x - (B/D)*y) =
      D*z - A*x - B*y + A%D*x + B%D*y := by
    linear_combination -x * (Int.emod_add_mul_ediv A D) - y * (Int.emod_add_mul_ediv B D)
  have big : 0 < |D| := abs_pos.mpr ne
  have low : |z - (A/D)*x - (B/D)*y| ≤ |D*(z - (A/D)*x - (B/D)*y)| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
  rw [eq] at low
  have e := err A x hx
  have f := err B y hy
  apply low.trans
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h e)) f)

assert_kernel_only triangle_basis
assert_kernel_only minor_abs
assert_kernel_only residue_bound
end Zakharov.Slice
