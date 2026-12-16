import TetraStereo.Combinatorics.UniversalPatchRat

/-! # Exact rational representation of two-plane roots on the sphere

The inner radical comes from the cross term in the squared center
distance. The outer radicand is the remaining squared distance divided
by the squared length of the line direction. Its sign is checked before
using the square-root identity, including at a tangent intersection.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

private def center (r t : Row) : V :=
  let c := cp (lift r.a) (lift t.a)
  (‖c‖^2)⁻¹ • (r.face.h • cp (lift t.a) c + t.face.h • cp c (lift r.a))

private theorem center_coeff (r t : Row) (s : ℚ) :
    Real.sqrt (coeff r t s).A • lift (coeff r t s).u +
      Real.sqrt (coeff r t s).B • lift (coeff r t s).v = center r t := by
  simp only [center, coeff, Row.face, lift_smul, lift_dot, lift_cross, Rat.cast_div,
    real_inner_self_eq_norm_sq, smul_add, smul_smul]
  congr 2 <;> ring

private theorem square (u v w : Q) (A B : ℚ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (((1-dot u u*A-dot v v*B)/dot w w : ℚ) : ℝ) +
      ((-2*dot u v/dot w w : ℚ) : ℝ) * Real.sqrt ((A:ℝ)*B) =
    (1 - ‖Real.sqrt A • lift u + Real.sqrt B • lift v‖^2) / ‖lift w‖^2 := by
  have hA : (0 : ℝ) ≤ A := by exact_mod_cast ha
  have hB : (0 : ℝ) ≤ B := by exact_mod_cast hb
  push_cast
  rw [lift_dot, lift_dot, lift_dot, lift_dot, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.sqrt_mul hA,
    norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt hA, Real.sq_sqrt hB]
  ring

private theorem delta_coeff (r t : Row) (hr : r.Valid) (ht : t.Valid) (s : ℚ) :
    (coeff r t s).delta = (1-‖center r t‖^2) / ‖cp (lift r.a) (lift t.a)‖^2 := by
  rw [← center_coeff r t s, ← lift_cross]
  exact square (coeff r t s).u (coeff r t s).v (cross r.a t.a) r.rad t.rad hr ht

private theorem point_coeff (r t : Row) (s : ℚ) :
    (coeff r t s).point = center r t +
      (Real.sqrt (coeff r t s).delta * (s : ℝ)) • cp (lift r.a) (lift t.a) := by
  rw [Root.point, center_coeff]
  change _ + _ • lift (s • cross r.a t.a) = _
  rw [lift_smul, lift_cross, smul_smul]

private theorem norm_coeff (r t : Row) (s : ℚ) :
    ‖(coeff r t s).point‖^2 = ‖center r t‖^2 +
      (Real.sqrt (coeff r t s).delta * (s : ℝ))^2 * ‖cp (lift r.a) (lift t.a)‖^2 := by
  have orth : ⟪center r t, cp (lift r.a) (lift t.a)⟫_ℝ = 0 := by
    unfold center
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      Hinge.normal_right, Hinge.normal_left]
    ring
  rw [point_coeff, norm_add_sq_real, real_inner_smul_right, orth, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_zero, mul_zero, add_zero]

theorem complete (r t : Row) (hr : r.Valid) (ht : t.Valid)
    (ne : cp (lift r.a) (lift t.a) ≠ 0) (m : V) (hm : ‖m‖^2 = 1)
    (e : ⟪lift r.a,m⟫_ℝ = r.face.h) (f : ⟪lift t.a,m⟫_ℝ = t.face.h) :
    ∃ s ∈ ([1,-1] : List ℚ), 0 ≤ (coeff r t s).delta ∧ (coeff r t s).point = m := by
  have hit := hits_mem _ _ _ _ _ ne hm e f
  let c := cp (lift r.a) (lift t.a)
  let d := (1-‖center r t‖^2)/‖c‖^2
  change m ∈ [center r t + Real.sqrt d • c, center r t - Real.sqrt d • c] at hit
  have candidate : ∃ s ∈ ([1,-1] : List ℚ), (coeff r t s).point = m := by
    rcases List.mem_cons.mp hit with pos | neg
    · refine ⟨1, by simp, ?_⟩
      rw [point_coeff, delta_coeff r t hr ht, Rat.cast_one, mul_one]
      exact pos.symm
    refine ⟨-1, by simp, ?_⟩
    rw [point_coeff, delta_coeff r t hr ht, Rat.cast_neg, Rat.cast_one, mul_neg_one,
      neg_smul, ← sub_eq_add_neg]
    exact (List.mem_singleton.mp neg).symm
  obtain ⟨s,hs,eq⟩ := candidate
  refine ⟨s,hs,?_,eq⟩
  rw [delta_coeff r t hr ht]
  rw [← eq, norm_coeff] at hm
  apply div_nonneg _ (sq_nonneg _)
  rw [← hm, add_sub_cancel_left]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem unit (r t : Row) (hr : r.Valid) (ht : t.Valid)
    (ne : cp (lift r.a) (lift t.a) ≠ 0) (s : ℚ) (hs : s ∈ ([1,-1] : List ℚ))
    (good : 0 ≤ (coeff r t s).delta) : ‖(coeff r t s).point‖^2 = 1 := by
  have sg : (s : ℝ)^2 = 1 := by
    rw [List.mem_cons, List.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num
  rw [norm_coeff, mul_pow, sg, mul_one, Real.sq_sqrt good, delta_coeff r t hr ht,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)), add_sub_cancel]

assert_kernel_only complete
assert_kernel_only unit
end
end TetraStereo.Combinatorics.Universal.Patch
