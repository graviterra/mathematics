import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Module.Ray
import TetraStereo.Combinatorics.UniversalOrbitRingBudget

/-! # A quantitative straight-line embedding for every chain length

An endpoint test with a squared-length allowance of one quarter of
the squared bond length suffices for all points of the segment. Applying
it twice certifies separation for arbitrary disjoint bonds.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem segment_bound {a b p x : V} {r : ℝ} (hx : x ∈ segment ℝ a b)
    (ha : r + dist a b^2/4 ≤ dist a p^2)
    (hb : r + dist a b^2/4 ≤ dist b p^2) :
    r ≤ dist x p^2 := by
  rw [segment_eq_image] at hx
  obtain ⟨t,⟨lo,hi⟩,rfl⟩ := hx
  have e : dist ((1-t) • a + t • b) p^2 + t*(1-t)*dist a b^2 =
      (1-t)*dist a p^2 + t*dist b p^2 := by
    have u : (1-t) • a + t • b - p = (1-t) • (a-p) + t • (b-p) := by module
    have v : a - b = (a-p) - (b-p) := by abel
    simp only [dist_eq_norm,u,v,norm_add_sq_real,norm_sub_sq_real,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
    ring
  linarith only [e,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left hb lo,sq_nonneg ((t-1/2)*dist a b)]

variable {n : ℕ} {a b c d : Address n} {x y : V}

/-- Each point of a bond stays outside a ball about every other live atom. -/
theorem atom_bond (ab : bond a b ≠ 0) (hc : Present c) (ac : a ≠ c) (bc : b ≠ c)
    (hx : x ∈ segment ℝ (point a) (point b)) :
    1/4 + weight c ≤ dist x (point c)^2 := by
  obtain ⟨ha,hb,_⟩ := endpoints ab
  have u := (bonded_length ab).2
  have v := (bonded_length (a := b) (b := a) (by rw [comm]; exact ab)).2
  rw [dist_comm] at v
  apply segment_bound hx
  · linarith only [endpoint_gap ha hc ac,u]
  linarith only [endpoint_gap hb hc bc,v]

/-- Two closed bonds with no common label stay at least 0.50 Å apart. -/
theorem bond_gap (ab : bond a b ≠ 0) (cd : bond c d ≠ 0)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (hx : x ∈ segment ℝ (point a) (point b)) (hy : y ∈ segment ℝ (point c) (point d)) :
    1/2 ≤ dist x y := by
  obtain ⟨hc,hd,_⟩ := endpoints cd
  have u := (bonded_length cd).2
  have v := (bonded_length (a := d) (b := c) (by rw [comm]; exact cd)).2
  rw [dist_comm] at v
  rw [dist_comm]
  apply le_of_sq_le_sq _ dist_nonneg
  apply segment_bound hy
  · rw [dist_comm (point c) x]
    linarith only [atom_bond ab hc ac bc hx,u]
  rw [dist_comm (point d) x]
  linarith only [atom_bond ab hd ad bd hx,v]

/-- Two distinct incident bonds can meet only at their common atom. -/
theorem incident (ab : bond a b ≠ 0) (ac : bond a c ≠ 0) (bc : b ≠ c)
    (hb : x ∈ segment ℝ (point a) (point b)) (hc : x ∈ segment ℝ (point a) (point c)) :
    x = point a := by
  by_contra h
  have u : SameRay ℝ (x - point a) (point b - point a) :=
    (mem_segment_iff_wbtw.mp hb).sameRay_vsub_left
  have v : SameRay ℝ (x - point a) (point c - point a) :=
    (mem_segment_iff_wbtw.mp hc).sameRay_vsub_left
  have w := (u.symm.trans v (fun e => (h (sub_eq_zero.mp e)).elim)).norm_sub
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    dist_comm (point b) (point a),dist_comm (point c) (point a)] at w
  obtain ⟨pa,pb,ne⟩ := endpoints ab
  obtain ⟨_,pc,nc⟩ := endpoints ac
  have t := separated pa pb ne
  have s := separated pa pc nc
  have l := (bonded_length ab).1
  have r := (bonded_length ac).1
  have g := separated pb pc bc
  rw [w] at g
  exact (not_lt.mpr g) (abs_lt.mpr ⟨by linarith,by linarith⟩)

assert_kernel_only segment_bound
assert_kernel_only atom_bond
assert_kernel_only bond_gap
assert_kernel_only incident
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
