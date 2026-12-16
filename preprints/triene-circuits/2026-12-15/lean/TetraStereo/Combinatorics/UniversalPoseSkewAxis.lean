import TetraStereo.Combinatorics.UniversalTwistRaw

/-! # Two nonparallel axes fix the line of possible plane normals

No continuity, finiteness or bound on the set of poses is required.
A single positively aligned carrier then selects the orientation.
-/
namespace TetraStereo.Combinatorics.Universal.Pose
open HexagonStrip Twist
open scoped InnerProductSpace

variable {a b m n u : V}

/-- The candidate line has just two unit representatives. -/
theorem skew_candidate (ne : cp a b ≠ 0)
    (ma : ⟪a,m⟫_ℝ = 0) (mb : ⟪b,m⟫_ℝ = 0) (one : ‖m‖ = 1) :
    m = unit (cp a b) ∨ m = -unit (cp a b) := by
  have cross : cp m (cp a b) = 0 := by
    rw [triple_cp,real_inner_comm b m,mb,real_inner_comm a m,ma]
    simp
  have line : ⟪m,cp a b⟫_ℝ • m = cp a b := by
    have e : cp m (cp m (cp a b)) = 0 := by
      rw [cross]
      ext i
      fin_cases i <;> simp [cp]
    rw [triple_cp,real_inner_self_eq_norm_sq,one,one_pow,one_smul,sub_eq_zero] at e
    exact e
  have mag := congrArg norm line
  rw [norm_smul,one,mul_one,Real.norm_eq_abs] at mag
  have nz := norm_ne_zero_iff.mpr ne
  rcases le_total 0 ⟪m,cp a b⟫_ℝ with h|h
  · rw [abs_of_nonneg h] at mag
    rw [mag] at line
    left
    unfold unit
    exact (inv_smul_smul₀ nz m).symm.trans (congrArg (‖cp a b‖⁻¹ • ·) line)
  rw [abs_of_nonpos h] at mag
  have d : ‖cp a b‖ • (-m) = cp a b := by
    rw [← mag,neg_smul,smul_neg,neg_neg,line]
  right
  apply neg_injective
  rw [neg_neg]
  unfold unit
  exact (inv_smul_smul₀ nz (-m)).symm.trans (congrArg (‖cp a b‖⁻¹ • ·) d)

/-- One strictly positive sign on a shared carrier resolves the ambiguity. -/
theorem skew_oriented (ne : cp a b ≠ 0)
    (ma : ⟪a,m⟫_ℝ = 0) (mb : ⟪b,m⟫_ℝ = 0) (one : ‖m‖ = 1)
    (pos : 0 < ⟪m,u⟫_ℝ)
    (na : ⟪a,n⟫_ℝ = 0) (nb : ⟪b,n⟫_ℝ = 0) (one' : ‖n‖ = 1)
    (pos' : 0 < ⟪n,u⟫_ℝ) :
    m = n := by
  rcases skew_candidate ne ma mb one with rfl|rfl <;>
    rcases skew_candidate ne na nb one' with rfl|rfl
  · rfl
  · rw [inner_neg_left] at pos'
    linarith
  · rw [inner_neg_left] at pos
    linarith
  rfl

assert_kernel_only skew_candidate
assert_kernel_only skew_oriented
end TetraStereo.Combinatorics.Universal.Pose
