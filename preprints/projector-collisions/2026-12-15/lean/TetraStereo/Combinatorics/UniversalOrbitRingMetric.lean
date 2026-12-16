import TetraStereo.Combinatorics.UniversalOrbitRingGrid

/-! # From local grid distances to real distances at any two blocks -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def block (k i : ℕ) : Grid := grid i + (k : ℤ) • step

theorem coord_eq (k i : ℕ) : coord k i = angstrom (block k i) := by
  ext d
  simp [coord,block,angstrom]
  ring

theorem metric (k i l j : ℕ) :
    ((squareLen (block l j - block k i) : ℤ) : ℝ) =
      (dist (positions (coord k) i) (positions (coord l) j) * 10000)^2 := by
  rw [dist_comm,dist_eq_norm,mul_pow,← real_inner_self_eq_norm_sq]
  simp only [positions,coord_eq,← lift_sub,← lift_dot,squareLen,dot,angstrom,Pi.sub_apply]
  push_cast
  ring

theorem same_grid (k i j : ℕ) : block k j - block k i = grid j - grid i :=
  add_sub_add_right_eq_sub _ _ _

theorem next_grid (k i j : ℕ) : block (k+1) j - block k i = grid j + step - grid i := by
  ext d
  simp [block]
  ring

/-- Blocks at least two junctions apart have a vertical separation of
at least 7.8074 Å, independently of the other two coordinates. -/
theorem far_grid {k l : ℕ} (h : k+1 < l) (i j : Fin 66) :
    (78074 : ℤ)^2 ≤ squareLen (block l j - block k i) := by
  have z : (78074 : ℤ) ≤ (block l j - block k i) 2 := by
    change 78074 ≤ grid j 2 + (l : ℤ)*89037 - (grid i 2 + (k : ℤ)*89037)
    have u := (slab i).2
    have v := (slab j).1
    omega
  unfold squareLen
  exact le_trans (pow_le_pow_left₀ (by decide) z 2)
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem within_metric {d : ℝ} {m : ℤ} {r : ℕ × ℕ} (hd : 0 ≤ d)
    (e : (m : ℝ) = (d*10000)^2) (h : Within r m) :
    (r.1 : ℝ)/10000 ≤ d ∧ (r.2 ≠ 0 → d ≤ (r.2 : ℝ)/10000) := by
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [← e]
    exact_mod_cast h.1
  intro k
  rw [le_div_iff₀ (by norm_num)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← e]
  exact_mod_cast h.2 k

assert_kernel_only metric
assert_kernel_only far_grid
assert_kernel_only within_metric
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
