import TetraStereo.Combinatorics.UniversalMolDistanceLocalGram

/-!
# Composition of real and oriented axial readings

The scalar g is the inner product of the two unnormalized transverse
normals. Multiplication of successive readings eliminates the intermediate
normal up to its squared length. The polynomial identities remain valid
when an axis or a transverse normal vanishes.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
open HexagonStrip
open scoped InnerProductSpace

noncomputable def g (u x y : V) := ‖u‖^2 * ⟪x,y⟫_ℝ - ⟪u,x⟫_ℝ * ⟪u,y⟫_ℝ

theorem g_diag (u x : V) : 0 ≤ g u x x := by
  rw [g,real_inner_self_eq_norm_sq,← cp_norm,← sq,add_sub_cancel_right]
  exact sq_nonneg _

theorem real_product (u x y z : V) :
    g u x y * g u y z - ‖u‖^2 * det u x y * det u y z = g u y y * g u x z := by
  rw [mul_assoc (‖u‖^2),HexagonOrbit.mixed_gram,real_inner_self_eq_norm_sq u,
    real_inner_comm u x,real_inner_comm u y]
  unfold g
  ring

private theorem expand (u x y z w : V) :
    ⟪w,x⟫_ℝ * det u y z + ⟪w,y⟫_ℝ * det u z x + ⟪w,z⟫_ℝ * det u x y =
      ⟪w,u⟫_ℝ * det x y z := by
  have linear : det u y z • x + det u z x • y + det u x y • z = det x y z • u := by
    ext i
    fin_cases i <;> simp [det] <;> ring
  have h := congrArg (fun p : V => ⟪w,p⟫_ℝ) linear
  simpa only [inner_add_right,real_inner_smul_right,mul_comm] using h

theorem volume (u x y z : V) :
    ‖u‖^2 * det x y z =
      ⟪u,x⟫_ℝ * det u y z + ⟪u,y⟫_ℝ * det u z x + ⟪u,z⟫_ℝ * det u x y := by
  rw [expand u x y z u,real_inner_self_eq_norm_sq]

theorem imag_product (u x y z : V) :
    det u x y * g u y z + g u x y * det u y z = g u y y * det u x z := by
  have h := expand u x y z y
  have k := volume u x y z
  have flip : det u z x = -det u x z := by unfold det; ring
  rw [real_inner_comm x y,real_inner_comm u y,flip] at h
  rw [flip] at k
  unfold g
  linear_combination (‖u‖^2) * h + ⟪u,y⟫_ℝ * k

assert_kernel_only g_diag
assert_kernel_only real_product
assert_kernel_only imag_product
assert_kernel_only volume

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
