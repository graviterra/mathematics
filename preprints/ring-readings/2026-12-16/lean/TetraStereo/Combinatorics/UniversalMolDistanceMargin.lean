import Mathlib.Analysis.Normed.Operator.Basic
import TetraStereo.Combinatorics.UniversalMolDistanceSide

/-! # A strict affine margin controls errors in squared distances

The cut uses each upper endpoint within one block and each lower endpoint
across the two blocks. Only errors in the adverse direction matter.
The factor two comes from counting ordered pairs in the distance form.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Five
open Universal
variable {I : Type} [Fintype I] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {lo hi : I → I → ℝ}

theorem cut_margin_le (p : I → V) (c : I → Bool) (e : ℝ)
    (err : ∀ i j, ‖p i-p j‖^2 - e ≤ lo i j ∧ hi i j ≤ ‖p i-p j‖^2 + e)
    (w : I → ℝ) (bal : ∑ i, w i = 0)
    (sgn : ∀ i, if c i then 0 ≤ w i else w i ≤ 0) :
    2 * ‖∑ i, w i • p i‖^2 - e * (∑ i, |w i|)^2 ≤ Flip.form (Flip.cut lo hi c) w := by
  have point (i j : I) :
      w i * w j * Flip.cut lo hi c i j ≤ w i * w j * ‖p i-p j‖^2 + |w i| * |w j| * e := by
    obtain ⟨a,b⟩ := err i j
    have u := sgn i
    have v := sgn j
    cases ci : c i <;> cases cj : c j <;> simp [ci,cj,Flip.cut] at u v ⊢
    · rw [abs_of_nonpos u,abs_of_nonpos v,neg_mul_neg,← mul_add]
      exact mul_le_mul_of_nonneg_left b (mul_nonneg_of_nonpos_of_nonpos u v)
    · rw [abs_of_nonpos u,abs_of_nonneg v,neg_mul,neg_mul,← sub_eq_add_neg,← mul_sub]
      exact mul_le_mul_of_nonpos_left a (mul_nonpos_of_nonpos_of_nonneg u v)
    · rw [abs_of_nonneg u,abs_of_nonpos v,mul_neg,neg_mul,← sub_eq_add_neg,← mul_sub]
      exact mul_le_mul_of_nonpos_left a (mul_nonpos_of_nonneg_of_nonpos u v)
    rw [abs_of_nonneg u,abs_of_nonneg v,← mul_add]
    exact mul_le_mul_of_nonneg_left b (mul_nonneg u v)
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => point i j
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at total
  rw [← Flip.form_sq_dist p w bal,Flip.form,Flip.form]
  linarith only [total]

theorem strictSide_of_margin_K (p : I → V) (c : I → Bool) (f : StrongDual ℝ V)
    (t m e K : ℝ) (hk : 0 < K) (hf : ‖f‖ ≤ K) (hm : 0 < m)
    (sep : ∀ i, if c i then t + m ≤ f (p i) else f (p i) ≤ t - m)
    (err : ∀ i j, ‖p i-p j‖^2 - e ≤ lo i j ∧ hi i j ≤ ‖p i-p j‖^2 + e)
    (small : e*K^2 < 2*m^2) : StrictSide lo hi c := by
  intro w bal nz sgn
  have point (i : I) : |w i| * m ≤ w i * (f (p i) - t) := by
    have s := sep i
    have h := sgn i
    cases ci : c i <;> simp [ci] at h s
    · rw [abs_of_nonpos h,neg_mul,← mul_neg]
      exact mul_le_mul_of_nonpos_left (by linarith only [s]) h
    rw [abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (by linarith only [s]) h
  have dist : (∑ i, |w i|) * m ≤ K * ‖∑ i, w i • p i‖ := by
    calc
      _ ≤ f (∑ i, w i • p i) := by
        have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,bal,zero_mul,sub_zero] at total
        simpa only [map_sum,map_smul,smul_eq_mul] using total
      _ ≤ ‖f (∑ i, w i • p i)‖ := le_abs_self _
      _ ≤ _ := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  have mass : 0 < ∑ i, |w i| := Finset.sum_pos' (fun i _ => abs_nonneg _)
    ⟨j,Finset.mem_univ _,abs_pos.mpr hj⟩
  apply lt_of_lt_of_le _ (cut_margin_le p c e err w bal sgn)
  apply sub_pos.mpr
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hk)).mp
  calc
    _ = (e*K^2) * (∑ i, |w i|)^2 := by ring
    _ < 2*m^2 * (∑ i, |w i|)^2 := mul_lt_mul_of_pos_right small (sq_pos_of_pos mass)
    _ = 2 * ((∑ i, |w i|)*m)^2 := by ring
    _ ≤ 2 * (K * ‖∑ i, w i • p i‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos mass hm).le dist 2) (by norm_num)
    _ = _ := by ring

theorem strictSide_of_margin (p : I → V) (c : I → Bool) (f : StrongDual ℝ V)
    (t m e : ℝ) (hf : ‖f‖ ≤ 1) (hm : 0 < m)
    (sep : ∀ i, if c i then t + m ≤ f (p i) else f (p i) ≤ t - m)
    (err : ∀ i j, ‖p i-p j‖^2 - e ≤ lo i j ∧ hi i j ≤ ‖p i-p j‖^2 + e)
    (small : e < 2*m^2) : StrictSide lo hi c :=
  strictSide_of_margin_K p c f t m e 1 zero_lt_one hf hm sep err (by simpa using small)

assert_kernel_only cut_margin_le
assert_kernel_only strictSide_of_margin_K
assert_kernel_only strictSide_of_margin
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Five
