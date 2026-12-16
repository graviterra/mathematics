import TetraStereo.Combinatorics.UniversalConicMeasureBasic

/-! # Three transverse sensors with six independent squared projections

Each instrument tests a squared projection from above and a different
orthogonal squared projection from below. Dials are numbered in the
order of the three axes followed by the three signed carriers.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
open HexagonStrip FM
open scoped InnerProductSpace

def axis : Fin 3 → Q := ![![40,1,1],![1,40,1],![1,1,40]]

def carrier : Fin 3 → Q := ![![-1,20,20],![20,-1,20],![20,20,-1]]

def device (i : Fin 3) : Sensor 6 :=
  ⟨⟨axis i,fun _ => carrier i⟩,Measure.dial (i.castAdd 3),Measure.dial (i.natAdd 3),false⟩

theorem transverse : ∀ i, dot (axis i) (carrier i) = 0 := by decide +kernel

theorem axis_sq (i : Fin 3) : ‖lift (axis i)‖^2 = 1602 := by
  have e : ∀ i, dot (axis i) (axis i) = 1602 := by decide +kernel
  rw [← real_inner_self_eq_norm_sq,← lift_dot,e]
  norm_num

theorem carrier_sq (i : Fin 3) : ‖lift (carrier i)‖^2 = 801 := by
  have e : ∀ i, dot (carrier i) (carrier i) = 801 := by decide +kernel
  rw [← real_inner_self_eq_norm_sq,← lift_dot,e]
  norm_num

noncomputable def measured (m : V) : Fin 6 → ℝ :=
  Fin.append (fun i => ⟪lift (axis i),m⟫_ℝ^2 / ‖lift (axis i)‖^2)
    (fun i => ⟪m,lift (carrier i)⟫_ℝ^2 / ‖lift (carrier i)‖^2)

theorem measured_upper (m : V) (i : Fin 3) :
    measured m (i.castAdd 3) = ⟪lift (axis i),m⟫_ℝ^2 / ‖lift (axis i)‖^2 :=
  Fin.append_left _ _ _

theorem measured_lower (m : V) (i : Fin 3) :
    measured m (i.natAdd 3) = ⟪m,lift (carrier i)⟫_ℝ^2 / ‖lift (carrier i)‖^2 :=
  Fin.append_right _ _ _

def balance : Dial 6 := ⟨0,Fin.append (fun _ : Fin 3 => 80/71) (fun _ : Fin 3 => -9/71)⟩

theorem slope_upper (i : Fin 3) : 0 < balance.slope (i.castAdd 3) := by
  simp only [balance,Fin.append_left]
  norm_num

theorem slope_lower (i : Fin 3) : balance.slope (i.natAdd 3) < 0 := by
  simp only [balance,Fin.append_right]
  norm_num

assert_kernel_only transverse
assert_kernel_only axis_sq
assert_kernel_only carrier_sq
assert_kernel_only measured_upper
assert_kernel_only measured_lower
assert_kernel_only slope_upper
assert_kernel_only slope_lower
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
