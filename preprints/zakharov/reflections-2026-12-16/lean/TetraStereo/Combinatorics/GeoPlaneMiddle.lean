import TetraStereo.Combinatorics.GeoPlaneCone

/-!
# Interior labels on a middle level

Three distinct ordered values of r at x=1 permit positive weights on all
labels with integral average (1,r_middle). The two outer levels supply
the remaining direction. There is no restriction on the other labels.
-/
namespace Zakharov.Family.Plane
open Finset
open scoped Classical
variable {n : ℕ} {x r : Fin n → ℤ}

private theorem normalized {w : Fin n → ℝ} {s : ℤ} (hw : 0 < ∑ i, w i)
    (h : ∑ i, w i * ((x i:ℝ) - s) = 0) :
    ∑ i, (∑ j, w j)⁻¹ * w i * (x i:ℝ) = s := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_eq_zero] at h
  simp only [mul_assoc,← mul_sum,h,inv_mul_cancel_left₀ hw.ne']

theorem Cone.positive [Nonempty (Fin n)] {p q : ℤ}
    (hxy : ∀ t w, Cone x r p q t w) :
    ∃ θ : Fin n → ℝ, (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧
      ∑ i, θ i * (x i : ℝ) = p ∧ ∑ i, θ i * (r i : ℝ) = q := by
  obtain ⟨θ,hn,hx,hy⟩ := hxy (-∑ i, ((x i:ℝ) - p)) (-∑ i, ((r i:ℝ) - q))
  let w := fun i => 1 + θ i
  have hp (i) : 0 < w i := add_pos_of_pos_of_nonneg one_pos (hn i)
  have ht : 0 < ∑ i, w i := sum_pos (fun i _ => hp i) univ_nonempty
  refine ⟨fun i => (∑ j, w j)⁻¹ * w i, fun i => mul_pos (inv_pos.mpr ht) (hp i),
    by rw [← mul_sum,inv_mul_cancel₀ ht.ne'], normalized ht ?_, normalized ht ?_⟩ <;>
    simp only [w,add_mul,one_mul,sum_add_distrib,hx,hy,add_neg_cancel]

theorem middle {a b i j k : Fin n} (ha : x a = 0) (hb : x b = 2)
    (hi : x i = 1) (_hj : x j = 1) (hk : x k = 1)
    (hij : r i < r j) (hjk : r j < r k) :
    ∃ θ : Fin n → ℝ, (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧
      ∑ i, θ i * (x i : ℝ) = 1 ∧ ∑ i, θ i * (r i : ℝ) = r j := by
  letI : Nonempty (Fin n) := ⟨a⟩
  have l := site r x (r j) 1 i
  have u := site r x (r j) 1 k
  simp only [hi,hk,sub_self] at l u
  have l' : (r i:ℝ) - r j < 0 := sub_neg.mpr (by exact_mod_cast hij)
  have u' : 0 < (r k:ℝ) - r j := sub_pos.mpr (by exact_mod_cast hjk)
  have hc := Cone.full (l.all_x l' u u') (site r x (r j) 1 a)
    (by rw [ha]; norm_num) (site r x (r j) 1 b) (by rw [hb]; norm_num)
  obtain ⟨θ,hp,ht,hr,hx⟩ := Cone.positive hc
  exact ⟨θ,hp,ht,by simpa using hx,hr⟩

assert_kernel_only Cone.positive
assert_kernel_only middle
end Zakharov.Family.Plane
