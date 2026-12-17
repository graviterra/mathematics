import TetraStereo.Combinatorics.GeoSolid

/-!
# A bounded three-label relation through any prescribed point

In coordinates centered at the prescribed barycenter, rotate one
direction to the horizontal, without rescaling the lattice. The
minimum horizontal-to-vertical ratio in the upper half-plane chooses
a supporting ray. A strictly positive average forces another point
on its far side, necessarily in the lower closed half-plane.
-/
namespace Zakharov.Slice
open Finset Family
open scoped Classical
variable {m : ℕ} {θ : Fin m → ℝ} {x y : Row (Fin m)}

private theorem counterweight
    (pos : ∀ i, 0 < θ i)
    (X : ∑ i, θ i * (x i : ℝ) = 0) (Y : ∑ i, θ i * (y i : ℝ) = 0)
    (a b : ℤ) (i : Fin m) (hi : 0 < a*x i+b*y i) : ∃ k, a*x k+b*y k < 0 := by
  by_contra! h
  have z : 0 < ∑ j, θ j * ((a*x j+b*y j : ℤ) : ℝ) :=
    sum_pos' (fun j _ => mul_nonneg (pos j).le (by exact_mod_cast h j))
      ⟨i,mem_univ _,mul_pos (pos i) (by exact_mod_cast hi)⟩
  simp only [Int.cast_add,Int.cast_mul,mul_add,sum_add_distrib,
    mul_left_comm (θ _) (a:ℝ),mul_left_comm (θ _) (b:ℝ),← mul_sum,
    X,Y,mul_zero,add_zero,lt_self_iff_false] at z

private theorem short_product {u v : ℤ} (hu : -6 ≤ u ∧ u ≤ 6) (hv : -6 ≤ v ∧ v ≤ 6) :
    -36 ≤ u*v ∧ u*v ≤ 36 := by
  have bound : |u*v| ≤ 6*6 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr hu) (abs_le.mpr hv) (abs_nonneg _) (by decide)
  exact abs_le.mp bound

theorem cone_relation (x y : Row (Fin m))
    (hx : ∀ i, -6 ≤ x i ∧ x i ≤ 6) (hy : ∀ i, -6 ≤ y i ∧ y i ≤ 6)
    (θ : Fin m → ℝ) (pos : ∀ i, 0 < θ i)
    (X : ∑ i, θ i * (x i : ℝ) = 0) (Y : ∑ i, θ i * (y i : ℝ) = 0) (i : Fin m) :
    ∃ (j k : Fin m) (a b c : ℤ), 0 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c ≤ 216 ∧
      a*x i+b*x j+c*x k = 0 ∧ a*y i+b*y j+c*y k = 0 := by
  by_cases origin : x i = 0 ∧ y i = 0
  · exact ⟨i,i,1,0,0,by decide,by decide,by decide,by decide,
      by simp [origin.1],by simp [origin.2]⟩
  let h (j) := x i*y j-y i*x j
  let w (j) := x i*x j+y i*y j
  have wi : 0 < w i := by
    unfold w
    rw [← sq,← sq]
    rcases not_and_or.mp origin with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have bh (j) : -72 ≤ h j ∧ h j ≤ 72 := by
    unfold h
    have := short_product (hx i) (hy j)
    have := short_product (hy i) (hx j)
    omega
  by_cases point : ∃ j, 0 < h j
  · let S := univ.filter fun j => 0 < h j
    have hs : S.Nonempty := by
      obtain ⟨j,hj⟩ := point
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    obtain ⟨j,hj,small⟩ := S.exists_min_image (fun j => (w j : ℝ)/h j) hs
    have up := (mem_filter.mp hj).2
    obtain ⟨k,hk⟩ := counterweight pos X Y (y j) (-x j) i (by
      unfold h at up
      linarith)
    let D := x j*y k-y j*x k
    have positive : 0 < D := by unfold D; linarith
    have down : h k ≤ 0 := by
      by_contra! hk'
      have ratio := small k (mem_filter.mpr ⟨mem_univ _,hk'⟩)
      have le : w j*h k ≤ w k*h j := by
        exact_mod_cast (div_le_div_iff₀ (by exact_mod_cast up : 0 < (h j : ℝ))
          (by exact_mod_cast hk' : 0 < (h k : ℝ))).mp ratio
      have eq : w j*h k - w k*h j = w i*D := by unfold w h D; ring
      exact (mul_pos wi positive).not_ge (eq ▸ sub_nonpos.mpr le)
    refine ⟨j,k,D,-h k,h j,positive,neg_nonneg.mpr down,up.le,?_,?_,?_⟩
    · have := bh k
      have := bh j
      have := short_product (hx j) (hy k)
      have := short_product (hy j) (hx k)
      unfold D
      omega
    · unfold D h
      ring
    · unfold D h
      ring
  · push_neg at point
    obtain ⟨k,hk⟩ := counterweight pos X Y (x i) (y i) i wi
    have hk' : h k = 0 := by
      by_contra he
      have hn := lt_of_le_of_ne (point k) he
      obtain ⟨j,hh⟩ := counterweight pos X Y (y i) (-x i) k (by unfold h at hn; linarith)
      have := point j
      unfold h at this
      linarith
    refine ⟨k,i,-w k,w i,0,neg_pos.mpr hk,wi.le,le_rfl,?_,?_,?_⟩
    · have := short_product (hx i) (hx i)
      have := short_product (hy i) (hy i)
      have := short_product (hx i) (hx k)
      have := short_product (hy i) (hy k)
      unfold w
      omega
    · unfold w
      unfold h at hk'
      linear_combination -y i*hk'
    · unfold w
      unfold h at hk'
      linear_combination x i*hk'

assert_kernel_only cone_relation
end Zakharov.Slice
