import TetraStereo.HollowStripCap

/-! Moment bound for projections retaining an interval coordinate.
The base is the whole closed interval. No positive area assumption on
the central section or the endpoint sections is needed. -/
open Set MeasureTheory
namespace Hollow.Strip
open Diameter Slicing

variable {d : ℕ} {K : Set (ℝ × Space d)}

theorem fibres (hb : base K = Icc (-1:ℝ) 1) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (fibre K x).Nonempty := by
  rw [← hb] at hx
  obtain ⟨⟨y,z⟩,hz,rfl⟩ := hx
  exact ⟨z,hz⟩

theorem strip (hk : IsCompact K) (cv : Convex ℝ K) (hb : base K = Icc (-1:ℝ) 1) :
    volume.real K ≤ volume.real (fibre K 0) * (2^(d+1)/((d:ℝ)+1)) := by
  have low : (-1:ℝ) ≤ 1 := by norm_num
  have it := bounded_mass hk
  rw [hb] at it
  rw [fubini hk,hb,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le low]
  by_cases hd : d = 0
  · subst d
    have one : ∀ t ∈ Icc (-1:ℝ) 1, mass K t = 1 := fun t ht => point_mass (fibres hb ht)
    rw [intervalIntegral.integral_congr (f := mass K) (g := fun _ => 1)
      (by rw [uIcc_of_le low]; exact fun t ht => one t ht),
      point_mass (fibres hb (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1))]
    norm_num
  let q := fun t => (mass K t)^((d:ℝ)⁻¹)
  have nonneg (t) : 0 ≤ q t := Real.rpow_nonneg measureReal_nonneg _
  have power (t) : q t ^ d = mass K t :=
    Real.rpow_inv_natCast_pow measureReal_nonneg hd
  have pair : ∀ x ∈ Ico (-1:ℝ) 0, ∀ y ∈ Ioc (0:ℝ) 1,
      y*q x - x*q y ≤ (y-x)*q 0 := by
    intro x hx y hy
    have den := sub_pos.mpr (hx.2.trans hy.1)
    have nx := fibres hb (show x ∈ Icc (-1:ℝ) 1 from ⟨hx.1,hx.2.le.trans zero_le_one⟩)
    have ny := fibres hb (show y ∈ Icc (-1:ℝ) 1 from ⟨by linarith [hy.1],hy.2⟩)
    have sp := div_nonneg hy.1.le den.le
    have tp := div_nonneg (neg_nonneg.mpr hx.2.le) den.le
    have add : y/(y-x) + -x/(y-x) = 1 := by field_simp;ring
    have mix : ∀ a ∈ fibre K x, ∀ b ∈ fibre K y,
        (y/(y-x)) • a + (-x/(y-x)) • b ∈ fibre K 0 := by
      intro a ha b hb'
      have u := cv (show (x,a) ∈ K from ha) (show (y,b) ∈ K from hb') sp tp add
      change (y/(y-x)*x + -x/(y-x)*y,_) ∈ K at u
      rw [show y/(y-x)*x + -x/(y-x)*y = 0 by ring] at u
      exact u
    have z := weighted (compact hk x) (compact hk y) (compact hk 0) nx ny sp tp mix
      (nonneg x) (nonneg y) (power x).le (power y).le
    have b : y/(y-x)*q x + -x/(y-x)*q y ≤ q 0 := by
      by_contra! gt
      exact z.not_gt ((power 0).symm.trans_lt (pow_lt_pow_left₀ gt (nonneg 0) hd))
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ den] at b
    linarith only [b]
  have qi : IntervalIntegrable (fun t => q t ^ d) volume (-1) 1 := by
    simp only [power]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le low).mpr (it.mono_set Ioc_subset_Icc_self)
  simpa only [power,mass] using integrated d nonneg pair qi

theorem normalized (hk : IsCompact K) (cv : Convex ℝ K) (hb : base K = Icc (-1:ℝ) 1) :
    ((d+1).factorial:ℝ)*volume.real K ≤
      (Half.weight d:ℝ)*volume.real (fibre K 0) := by
  refine (mul_le_mul_of_nonneg_left (strip hk cv hb) (Nat.cast_nonneg _)).trans_eq ?_
  unfold Half.weight
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem reverse {S : Set (Space d × ℝ)} (hk : IsCompact S) (cv : Convex ℝ S)
    (hb : Prod.snd '' S = Icc (-1:ℝ) 1) :
    ((d+1).factorial:ℝ)*volume.real S ≤
      (Half.weight d:ℝ)*volume.real {x : Space d | (x,0) ∈ S} := by
  let e := LinearEquiv.prodComm ℝ (Space d) ℝ
  have c : IsCompact (e '' S) := hk.image continuous_swap
  have b : base (e '' S) = Icc (-1:ℝ) 1 := by
    unfold base
    rw [image_image]
    exact hb
  have eq : fibre (e '' S) 0 = {x : Space d | (x,0) ∈ S} := by
    ext x
    change e (x,0) ∈ e '' S ↔ (x,0) ∈ S
    exact e.injective.mem_set_image
  have p : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ × Space d) ≃ᵐ (Space d × ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have same : volume (e '' S) = volume S := by
    have im : e '' S = (MeasurableEquiv.prodComm : (ℝ × Space d) ≃ᵐ (Space d × ℝ)) ⁻¹' S := by
      ext x
      change x ∈ e '' S ↔ e.symm x ∈ S
      rw [← e.injective.mem_set_image,LinearEquiv.apply_symm_apply]
    rw [im,p.measure_preimage_equiv]
  have z := normalized c (cv.linear_image e.toLinearMap) b
  rwa [eq,measureReal_def,same] at z

end Hollow.Strip
assert_kernel_only Hollow.Strip.fibres
assert_kernel_only Hollow.Strip.strip
assert_kernel_only Hollow.Strip.normalized
assert_kernel_only Hollow.Strip.reverse
#print axioms Hollow.Strip.strip
#print axioms Hollow.Strip.reverse
