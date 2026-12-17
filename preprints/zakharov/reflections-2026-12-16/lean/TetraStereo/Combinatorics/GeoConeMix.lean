import TetraStereo.Combinatorics.GeoConeSmall

/-! # Quantitative barycentric coordinates on a six-by-six integer square -/

namespace Zakharov.Slice
open Finset Family
variable {m : ℕ} {θ : Fin m → ℝ}

private theorem bound_center (x : Row (Fin m)) (hx : ∀ i, -2 ≤ x i ∧ x i ≤ 4)
    (q : ℤ) (pos : ∀ i, 0 < θ i) (tot : ∑ i, θ i = 1)
    (X : ∑ i, θ i * (x i : ℝ) = q) (i : Fin m) :
    -6 ≤ x i - q ∧ x i - q ≤ 6 := by
  have low : -2 ≤ (q:ℝ) := calc
    -2 = ∑ i, θ i * (-2) := by rw [← sum_mul,tot,one_mul]
    _ ≤ ∑ i, θ i * (x i : ℝ) := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast (hx j).1) (pos j).le
    _ = q := X
  have high : (q:ℝ) ≤ 4 := calc
    _ = ∑ i, θ i * (x i : ℝ) := X.symm
    _ ≤ ∑ i, θ i * 4 := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast (hx j).2) (pos j).le
    _ = 4 := by rw [← sum_mul,tot,one_mul]
  have l : -2 ≤ q := by exact_mod_cast low
  have h : q ≤ 4 := by exact_mod_cast high
  have := hx i
  omega

theorem cone_mix (x y : Row (Fin m)) (hx : ∀ i, -2 ≤ x i ∧ x i ≤ 4)
    (hy : ∀ i, -2 ≤ y i ∧ y i ≤ 4) (q r : ℤ)
    (θ : Fin m → ℝ) (pos : ∀ i, 0 < θ i) (tot : ∑ i, θ i = 1)
    (X : ∑ i, θ i * (x i : ℝ) = q) (Y : ∑ i, θ i * (y i : ℝ) = r) (i : Fin m) :
    ∃ μ : Fin m → ℝ, (∀ j, 0 ≤ μ j) ∧ 1/216 ≤ μ i ∧ (∑ j, μ j = 1) ∧
      (∑ j, μ j * (x j : ℝ) = q) ∧ (∑ j, μ j * (y j : ℝ) = r) := by
  obtain ⟨j,k,a,b,c,ha,hb,hc,cap,xz,yz⟩ :=
    cone_relation (fun t => x t-q) (fun t => y t-r) (bound_center x hx q pos tot X)
      (bound_center y hy r pos tot Y) θ pos
      (by simp [mul_sub,sum_sub_distrib,← sum_mul,X,tot])
      (by simp [mul_sub,sum_sub_distrib,← sum_mul,Y,tot]) i
  let u (t) : ℝ := (if t=i then (a:ℝ) else 0) +
    (if t=j then (b:ℝ) else 0) + (if t=k then (c:ℝ) else 0)
  let s : ℝ := (a:ℝ)+b+c
  have hu (t) : 0 ≤ u t := by
    unfold u
    split_ifs <;> positivity
  have hs : 0 < s := by unfold s; positivity
  have sum : ∑ t, u t = s := by simp [u,sum_add_distrib,s]
  have hi : 1 ≤ u i := by
    have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    have hb' : 0 ≤ (b:ℝ) := by exact_mod_cast hb
    have hc' : 0 ≤ (c:ℝ) := by exact_mod_cast hc
    unfold u
    simp only [if_true]
    split_ifs <;> linarith
  have avg (z : Row (Fin m)) (p : ℤ)
      (e : a*(z i-p)+b*(z j-p)+c*(z k-p) = 0) :
      (∑ t, s⁻¹ * u t * (z t : ℝ)) = p := by
    have e' : (a:ℝ)*((z i:ℝ)-p)+(b:ℝ)*((z j:ℝ)-p)+(c:ℝ)*((z k:ℝ)-p) = 0 := by
      exact_mod_cast e
    simp only [mul_assoc,←mul_sum]
    rw [inv_mul_eq_div, div_eq_iff hs.ne']
    simp [u,add_mul,ite_mul,sum_add_distrib,s]
    linear_combination e'
  refine ⟨fun t => s⁻¹*u t,fun t => mul_nonneg (inv_nonneg.mpr hs.le) (hu t),?_,
    by rw [← mul_sum,sum,inv_mul_cancel₀ hs.ne'],avg x q xz,avg y r yz⟩
  have le : s ≤ 216 := by unfold s; exact_mod_cast cap
  change 1/216 ≤ s⁻¹ * u i
  rw [inv_mul_eq_div]
  exact (div_le_div_iff₀ (by norm_num) hs).mpr (by linarith)

assert_kernel_only cone_mix
end Zakharov.Slice
