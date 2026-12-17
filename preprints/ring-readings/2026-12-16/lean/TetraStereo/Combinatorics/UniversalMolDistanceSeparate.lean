import TetraStereo.Combinatorics.UniversalFlipCutAffine

/-! # A single strict corner separates its two blocks

A zero in the balanced weight vector may be assigned either sign.
This lets a dependence on a subset obstruct every extension of its signs.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Five
open Universal

variable {I : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {lo hi : I → I → ℝ}

theorem cut_le_norm (p : I → V) (box : Flip.Box lo hi (fun i j => ‖p i - p j‖^2))
    (c : I → Bool) (w : I → ℝ) (bal : ∑ i, w i = 0)
    (sgn : ∀ i, if c i then 0 ≤ w i else w i ≤ 0) :
    Flip.form (Flip.cut lo hi c) w ≤ 2 * ‖∑ i, w i • p i‖^2 := by
  rw [← Flip.form_sq_dist p w bal]
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨a,b⟩ := box i j
  have u := sgn i
  have v := sgn j
  cases hi' : c i <;> cases hj' : c j <;> simp [hi',hj',Flip.cut] at u v ⊢
  · exact mul_le_mul_of_nonneg_left b (mul_nonneg_of_nonpos_of_nonpos u v)
  · exact mul_le_mul_of_nonpos_left a (mul_nonpos_of_nonpos_of_nonneg u v)
  · exact mul_le_mul_of_nonpos_left a (mul_nonpos_of_nonneg_of_nonpos u v)
  exact mul_le_mul_of_nonneg_left b (mul_nonneg u v)

theorem cut_indep (p : I → V) (box : Flip.Box lo hi (fun i j => ‖p i - p j‖^2))
    (c : I → Bool) (pd : Flip.PD (Flip.cut lo hi c)) (w : I → ℝ)
    (bal : ∑ i, w i = 0) (nz : w ≠ 0)
    (sgn : ∀ i, if c i then 0 ≤ w i else w i ≤ 0) :
    ∑ i, w i • p i ≠ 0 := by
  intro eq
  have pos := (pd w bal nz).trans_le (cut_le_norm p box c w bal sgn)
  simp [eq] at pos

assert_kernel_only cut_le_norm
assert_kernel_only cut_indep

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Five
