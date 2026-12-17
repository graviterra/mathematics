import TetraStereo.Combinatorics.WidePatches

/-!
# Excluding lattice points with a spanning cone of differences

At a lattice candidate (r,s), a nonnegative combination of differences
can correct the sum of the differences of all sites taken once. The
corrected weights are then positive at every site. This criterion works
with repeated sites.
-/
namespace Zakharov.Family.Plane
open Finset
open scoped Classical
variable {n : ℕ} {x y : Fin n → ℤ} {r s : ℤ} {a b c d : ℝ}

def Hollow (x y : Fin n → ℤ) : Prop :=
  ∀ θ : Fin n → ℝ, (∀ i, 0 < θ i) → ∑ i, θ i = 1 → ∀ r s : ℤ,
  (∑ i, θ i * (x i : ℝ)) = r → (∑ i, θ i * (y i : ℝ)) = s → False

def Cone (x y : Fin n → ℤ) (r s : ℤ) (a b : ℝ) : Prop :=
  ∃ θ : Fin n → ℝ, (∀ i, 0 ≤ θ i) ∧
    ∑ i, θ i * ((x i : ℝ) - r) = a ∧ ∑ i, θ i * ((y i : ℝ) - s) = b

theorem site (x y : Fin n → ℤ) (r s : ℤ) (i : Fin n) :
    Cone x y r s ((x i : ℝ) - r) ((y i : ℝ) - s) := by
  refine ⟨fun j => if j = i then 1 else 0,?_,?_,?_⟩
  · intro j; by_cases h : j = i <;> simp [h]
  · simp
  · simp

theorem Cone.add (u : Cone x y r s a b) (v : Cone x y r s c d) :
    Cone x y r s (a+c) (b+d) := by
  obtain ⟨θ,hθ,h₁,h₂⟩ := u
  obtain ⟨φ,hφ,h₃,h₄⟩ := v
  refine ⟨fun i => θ i + φ i,fun i => add_nonneg (hθ i) (hφ i),?_,?_⟩ <;>
    simp [add_mul,sum_add_distrib,h₁,h₂,h₃,h₄]

theorem Cone.scale (u : Cone x y r s a b) {t : ℝ} (ht : 0 ≤ t) :
    Cone x y r s (t*a) (t*b) := by
  obtain ⟨θ,hθ,h₁,h₂⟩ := u
  refine ⟨fun i => t*θ i,fun i => mul_nonneg ht (hθ i),?_,?_⟩ <;>
    simp only [mul_assoc,← mul_sum,h₁,h₂]

theorem Cone.all_x (u : Cone x y r s a 0) (ha : a < 0)
    (v : Cone x y r s b 0) (hb : 0 < b) (t : ℝ) : Cone x y r s t 0 := by
  by_cases h : 0 ≤ t
  · simpa only [mul_zero,div_mul_cancel₀ _ hb.ne'] using v.scale (div_nonneg h hb.le)
  · have h' : t ≤ 0 := le_of_not_ge h
    simpa only [mul_zero,div_mul_cancel₀ _ ha.ne] using
      u.scale (div_nonneg_of_nonpos h' ha.le)

theorem Cone.full (hx : ∀ t, Cone x y r s t 0)
    (u : Cone x y r s a b) (hb : b < 0)
    (v : Cone x y r s c d) (hd : 0 < d) (t w : ℝ) : Cone x y r s t w := by
  by_cases h : 0 ≤ w
  · simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,add_zero,div_mul_cancel₀ _ hd.ne'] using
      (v.scale (div_nonneg h hd.le)).add (hx (t - w/d*c))
  · have h' : w ≤ 0 := le_of_not_ge h
    simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,add_zero,div_mul_cancel₀ _ hb.ne] using
      (u.scale (div_nonneg_of_nonpos h' hb.le)).add (hx (t - w/b*a))

private theorem normalize {w : Fin n → ℝ} (hw : 0 < ∑ i, w i)
    (h : ∑ i, w i * ((x i:ℝ) - r) = 0) :
    ∑ i, (∑ j, w j)⁻¹ * w i * (x i:ℝ) = r := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_eq_zero] at h
  simp only [mul_assoc,← mul_sum,h,inv_mul_cancel_left₀ hw.ne']

theorem Hollow.block [Nonempty (Fin n)] (h : Hollow x y)
    (hxy : ∀ t w, Cone x y r s t w) : False := by
  obtain ⟨θ,hn,hx,hy⟩ := hxy (-∑ i, ((x i:ℝ) - r)) (-∑ i, ((y i:ℝ) - s))
  let w := fun i => 1 + θ i
  have hp (i) : 0 < w i := add_pos_of_pos_of_nonneg one_pos (hn i)
  have ht : 0 < ∑ i, w i := sum_pos (fun i _ => hp i) univ_nonempty
  refine h (fun i => (∑ j, w j)⁻¹ * w i) (fun i => mul_pos (inv_pos.mpr ht) (hp i))
    (by rw [← mul_sum,inv_mul_cancel₀ ht.ne']) r s (normalize ht ?_) (normalize ht ?_) <;>
    simp only [w,add_mul,one_mul,sum_add_distrib,hx,hy,add_neg_cancel]

theorem one_side (h : Hollow x y) {i j k : Fin n}
    (hi : x i = 0) (hiy : y i = 0) (hj : 2 ≤ x j) (hjy : y j = 0)
    (hk : 0 < y k) (t : Fin n) : 0 ≤ y t := by
  letI : Nonempty (Fin n) := ⟨i⟩
  by_contra! ht
  have u := site x y 1 0 i
  have v := site x y 1 0 j
  simp only [hi,hiy,hjy,Int.cast_zero,Int.cast_one,sub_zero] at u v
  have hj' : (2:ℝ) ≤ x j := by exact_mod_cast hj
  exact h.block (Cone.full (u.all_x (by norm_num) v (by linarith))
    (site _ _ _ _ t) (by simpa using ht) (site _ _ _ _ k) (by simpa using hk))

assert_kernel_only one_side
end Zakharov.Family.Plane
