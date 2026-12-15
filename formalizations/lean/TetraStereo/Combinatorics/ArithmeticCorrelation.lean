import TetraStereo.Combinatorics.ArithmeticMeans

/-!
# A projective measurement from pair correlations (Families 008 and 020)

The order of the two factors can be exchanged under a directional contrast.
Consequently summands invisible in every translate can be removed on both
sides of an autocorrelation. The remaining response of a shifted stripe
does not depend on the offset.
-/

namespace ArithmeticReconstruction
open scoped Classical
noncomputable section

variable {K E I : Type*} [Field K] [DecidableEq K] [AddCommGroup E] [Module K E]
  [Fintype E]

def cross (f g : E → ℝ) (h : E) : ℝ :=
  (∑ x, f x * g (x + h)) / Fintype.card E

theorem cross_swap (f g : E → ℝ) (h : E) : cross f g h = cross g f (-h) := by
  unfold cross
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight h)
  intro x
  simp [mul_comm]

def reflect (w : E →ₗ[K] K) : Equiv.Perm (Plane w) where
  toFun x := ⟨-x.val, by simp⟩
  invFun x := ⟨-x.val, by simp⟩
  left_inv x := by simp
  right_inv x := by simp

theorem cross_contrast_swap (w : E →ₗ[K] K) (f g : E → ℝ) :
    contrast w (cross f g) = contrast w (cross g f) := by
  have plane : (∑ h : Plane w, cross f g h.val) = ∑ h : Plane w, cross g f h.val :=
    Fintype.sum_equiv (reflect w) _ _ fun h => cross_swap f g h.val
  have full : (∑ h, cross f g h) = ∑ h, cross g f h :=
    Fintype.sum_equiv (Equiv.neg E) _ _ fun h => cross_swap f g h
  rw [contrast, plane, full]
  rfl

theorem contrast_scalar (w : E →ₗ[K] K) (a : ℝ) (g : E → ℝ) :
    contrast w (fun z => a * g z) = a * contrast w g := by
  simp only [contrast, ← Finset.mul_sum]
  ring

/-- Each translate of the second signal can be tested separately. -/
theorem cross_contrast (w : E →ₗ[K] K) (f g : E → ℝ) :
    contrast w (cross f g) = (Fintype.card E : ℝ)⁻¹ *
      ∑ x, f x * contrast w (fun z => g (x + z)) := by
  have h : cross f g = fun z => (Fintype.card E : ℝ)⁻¹ * ∑ x, f x * g (x + z) := by
    funext z
    simp [cross, div_eq_mul_inv, mul_comm]
  rw [h, contrast_scalar, contrast_sum w (fun x z => f x * g (x + z))]
  simp only [contrast_scalar]

/-- It suffices for the two readings to have the same contrast at every translate. -/
theorem autocorrelation_transfer (w : E →ₗ[K] K) (f g : E → ℝ)
    (h : ∀ x, contrast w (fun z => f (x+z)) = contrast w (fun z => g (x+z))) :
    contrast w (cross f f) = contrast w (cross g g) := by
  have step (r : E → ℝ) : contrast w (cross r f) = contrast w (cross r g) := by
    rw [cross_contrast, cross_contrast]
    simp only [h]
  exact (step f).trans ((cross_contrast_swap w f g).trans (step g))

def stripe (v : E →ₗ[K] K) (b : K) (a : ℝ) (x : E) : ℝ :=
  if v x = b then a else 0

variable [Fintype K]

theorem stripe_sum {w : E →ₗ[K] K} (hw : w ≠ 0) (b : K) (a : ℝ) :
    (∑ z, stripe w b a z) = Fintype.card (Plane w) * a := by
  obtain ⟨u, hu⟩ := normal hw
  rw [← (chart w u hu).sum_comp (stripe w b a), Fintype.sum_prod_type]
  calc
    _ = ∑ _ : Plane w, a := by
      apply Fintype.sum_congr
      intro x
      change (∑ t : K, stripe w b a (x.val + t • u)) = a
      simp [stripe, x.property, hu]
    _ = _ := by simp

theorem stripe_pair {w : E →ₗ[K] K} (hw : w ≠ 0) (b : K) (a : ℝ) :
    cross (stripe w b a) (stripe w b a) = stripe w 0 (a^2 / Fintype.card K) := by
  have hn : Nonempty (Plane w) := ⟨⟨0, map_zero w⟩⟩
  have hm : (Fintype.card (Plane w) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  funext h
  by_cases hh : w h = 0
  · have hmul (x : E) :
        stripe w b a x * stripe w b a (x+h) = stripe w b (a^2) x := by
      by_cases hx : w x = b <;> simp [stripe, hh, hx, pow_two]
    unfold cross
    simp only [hmul]
    rw [stripe_sum hw, ← plane_size hw, Nat.cast_mul]
    simp only [stripe, hh, if_true]
    field_simp
  · have hmul (x : E) : stripe w b a x * stripe w b a (x+h) = 0 := by
      by_cases hx : w x = b <;> simp [stripe, hx, hh]
    simp only [cross, hmul, Finset.sum_const_zero, zero_div]
    exact (if_neg hh).symm

theorem centered_stripe {w : E →ₗ[K] K} (hw : w ≠ 0) (a : ℝ) :
    contrast w (stripe w 0 a) = (1 - 1 / (Fintype.card K : ℝ)) * a := by
  have hn : Nonempty (Plane w) := ⟨⟨0, map_zero w⟩⟩
  have hm : (Fintype.card (Plane w) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [contrast, stripe_sum hw, ← plane_size hw, Nat.cast_mul]
  have hs (x : Plane w) : stripe w 0 a x.val = a := if_pos x.property
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

variable [Fintype I]

/-- A single shifted stripe plus arbitrary functions of other directions.
The offsets and shapes of the other signals do not enter the result. -/
theorem pair_reading {w : E →ₗ[K] K} (hw : w ≠ 0) (b : K) (a : ℝ)
    (v : I → E →ₗ[K] K) (hv : ∀ i, ¬ OnLine w (v i)) (g : I → K → ℝ)
    (f : E → ℝ) (hf : ∀ x, f x = stripe w b a x + ∑ i, g i (v i x)) :
    contrast w (cross f f) = ((Fintype.card K : ℝ) - 1) * a^2 / (Fintype.card K : ℝ)^2 := by
  have h (x : E) :
      contrast w (fun z => f (x+z)) = contrast w (fun z => stripe w b a (x+z)) := by
    have he (i : I) : contrast w (fun z => g i (v i (x+z))) = 0 := by
      simp only [map_add]
      exact off_line_zero hw (hv i) (fun r => g i (v i x + r))
    simp only [hf, contrast_add, contrast_sum w (fun i z => g i (v i (x+z))), he,
      Finset.sum_const_zero, add_zero]
  rw [autocorrelation_transfer w _ _ h, stripe_pair hw, centered_stripe hw]
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp

end

assert_kernel_only cross_swap
assert_kernel_only cross_contrast_swap
assert_kernel_only cross_contrast
assert_kernel_only autocorrelation_transfer
assert_kernel_only stripe_sum
assert_kernel_only stripe_pair
assert_kernel_only centered_stripe
assert_kernel_only pair_reading

end ArithmeticReconstruction
