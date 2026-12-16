import TetraStereo.Combinatorics.UniversalOrbitRingCloud

/-! # Unsigned measurements on the embedded chain

The probe uses the actual difference of the two double-bond endpoints
and the cross products from the four incident substituent arms. Their
normalized projections agree with those in the fixed frame, including
the carrier signs. No restriction on the projecting vector is needed.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip Twist
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ}

private theorem translated (k a b : ℕ)
    (ha : angstrom (grid a) = coordinates a) (hb : angstrom (grid b) = coordinates b) :
    positions (coord k) b - positions (coord k) a =
      positions coordinates b - positions coordinates a := by
  simp only [positions,← lift_sub,coord,ha,hb,add_sub_add_right_eq_sub]

theorem bond_vector (k : Fin n) (i : Fin 3) :
    point (probe k i).b - point (probe k i).a =
      ((334/10000 : ℚ) : ℝ) • lift (axis i) := by
  obtain ⟨ha,hb,_⟩ := retained i
  refine (translated k _ _ ha hb).trans ?_
  rw [← lift_smul,← axes]
  exact (lift_sub _ _).symm

theorem ray_vector (k : Fin n) (i : Fin 3) (j : Fin 4) :
    (probe k i).normals .E point j = (scale j : ℝ) • lift (carrier i) := by
  obtain ⟨ha,hb,h⟩ := retained i
  have d := translated k _ _ ha hb
  have a := translated k _ _ (h j).1 (h j).2
  have r : (probe k i).normals .E point j =
      (site i).normals .E (positions (coord k)) j := by fin_cases j <;> rfl
  rw [r,Site.normals,d,a,← lift_smul,← carriers]
  simp only [raw,Request.read,lift_cross,lift_sub,positions]

private theorem normalize {r : ℝ} (hr : 0 < r) (m v : V) :
    ⟪m,r • v⟫_ℝ / ‖r • v‖ = ⟪m,v⟫_ℝ / ‖v‖ := by
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_div_mul_left _ _ hr.ne'

private theorem scale_pos (j : Fin 4) : 0 < (scale j : ℝ) := by
  have h : ∀ i, 0 < scale i := by decide +kernel
  exact_mod_cast h j

theorem axis_normalized (k : Fin n) (i : Fin 3) (m : V) :
    ⟪point (probe k i).b - point (probe k i).a,m⟫_ℝ /
      ‖point (probe k i).b - point (probe k i).a‖ =
      ⟪lift (axis i),m⟫_ℝ / ‖lift (axis i)‖ := by
  rw [bond_vector,real_inner_comm m,real_inner_comm m (lift (axis i))]
  exact normalize (by norm_num) _ _

theorem ray_normalized (k : Fin n) (i : Fin 3) (j : Fin 4) (m : V) :
    ⟪m,(probe k i).normals .E point j⟫_ℝ / ‖(probe k i).normals .E point j‖ =
      ⟪m,lift (carrier i)⟫_ℝ / ‖lift (carrier i)‖ := by
  rw [ray_vector]
  exact normalize (scale_pos j) _ _

theorem ray_positive (k : Fin n) (i : Fin 3) (j : Fin 4) (m : V) :
    0 < ⟪m,(probe k i).normals .E point j⟫_ℝ ↔ 0 < ⟪m,lift (carrier i)⟫_ℝ := by
  rw [ray_vector,real_inner_smul_right,mul_pos_iff_of_pos_left (scale_pos j)]

theorem ray_normalized_positive (k : Fin n) (i : Fin 3) (j : Fin 4) (m : V) :
    0 < ⟪m,(probe k i).normals .E point j⟫_ℝ / ‖(probe k i).normals .E point j‖ ↔
      0 < ⟪m,lift (carrier i)⟫_ℝ := by
  have hv : 0 < ‖lift (carrier i)‖ := by nlinarith [carrier_sq i,norm_nonneg (lift (carrier i))]
  rw [ray_normalized,div_pos_iff_of_pos_right hv]

theorem axis_eq (k : Fin n) (i : Fin 3) (m : V) :
    ⟪point (probe k i).b - point (probe k i).a,m⟫_ℝ^2 /
      ‖point (probe k i).b - point (probe k i).a‖^2 = measured m (i.castAdd 3) := by
  rw [measured_upper,← div_pow,axis_normalized,div_pow]

theorem ray_eq (k : Fin n) (i : Fin 3) (j : Fin 4) (m : V) :
    ⟪m,(probe k i).normals .E point j⟫_ℝ^2 / ‖(probe k i).normals .E point j‖^2 =
      measured m (i.natAdd 3) := by
  rw [measured_lower,← div_pow,ray_normalized,div_pow]

def observed (k : Fin n) (m : V) : Fin 6 → ℝ :=
  Fin.append (fun i : Fin 3 => ⟪point (probe k i).b - point (probe k i).a,m⟫_ℝ^2 /
      ‖point (probe k i).b - point (probe k i).a‖^2)
    (fun i : Fin 3 => ⟪m,(probe k i).normals .E point 0⟫_ℝ^2 /
      ‖(probe k i).normals .E point 0‖^2)

theorem observed_eq (k : Fin n) (m : V) : observed k m = measured m := by
  funext j
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ j
  · intro i
    rw [observed,Fin.append_left,axis_eq]
  intro i
  rw [observed,Fin.append_right,ray_eq]

assert_kernel_only bond_vector
assert_kernel_only ray_vector
assert_kernel_only ray_positive
assert_kernel_only ray_normalized_positive
assert_kernel_only axis_eq
assert_kernel_only ray_eq
assert_kernel_only observed_eq
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
