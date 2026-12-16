import TetraStereo.Combinatorics.UniversalConicTripleRing
import TetraStereo.Combinatorics.UniversalFiberCircuitBasic

/-! # A common ordered reading with open or closed lower bounds -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
open HexagonStrip Twist FM Circuit
open scoped InnerProductSpace
noncomputable section

def check (strict : Bool) (i : Fin 3) (m : V) (z : Fin 6 → ℝ) :=
  let s := site i
  let p := positions coordinates
  Pose.Relax.Accepts (p s.b - p s.a) (s.normals .E p) m
    (z (i.castAdd 3)) (z (i.natAdd 3)) strict

theorem check_closed (i : Fin 3) (m : V) (z : Fin 6 → ℝ) :
    check false i m z ↔ reads i m z := Iff.rfl

theorem rescale_check {a m : V} {r : Fin 4 → V} {u t k : ℝ} {d : Fin 4 → ℝ}
    (hk : k ≠ 0) (hd : ∀ j, 0 < d j) (s : Bool) :
    Pose.Relax.Accepts (k • a) (fun j => d j • r j) m u t s ↔
      Pose.Relax.Accepts a r m u t s := by
  cases s
  · exact Frame.rescale hk hd
  have ax : ⟪k • a,m⟫_ℝ^2 ≤ u * ‖k • a‖^2 ↔ ⟪a,m⟫_ℝ^2 ≤ u * ‖a‖^2 := by
    rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,
      mul_left_comm u,mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hk)]
  have ray (i : Fin 4) : t * ‖d i • r i‖^2 < ⟪m,d i • r i⟫_ℝ^2 ↔
      t * ‖r i‖^2 < ⟪m,r i⟫_ℝ^2 := by
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,
      mul_left_comm t,mul_lt_mul_iff_right₀ (sq_pos_of_pos (hd i))]
  simp only [Pose.Relax.Accepts,if_true,ax,ray]
  simp [hk,real_inner_smul_right,mul_pos_iff_of_pos_left (hd _)]

theorem check_iff (s : Bool) (i : Fin 3) (m : V) (z : Fin 6 → ℝ) :
    check s i m z ↔ Pose.Relax.Accepts (lift (axis i)) (fun _ => lift (carrier i)) m
      (z (i.castAdd 3)) (z (i.natAdd 3)) s := by
  have ax : positions coordinates (site i).b - positions coordinates (site i).a =
      ((334/10000 : ℚ) : ℝ) • lift (axis i) := by
    rw [← lift_smul,← axes]
    exact (lift_sub _ _).symm
  have ray : (site i).normals .E (positions coordinates) =
      fun j => (scale j : ℝ) • lift (carrier i) := by
    funext j
    rw [← lift_smul,← carriers]
    simp only [raw,Request.read,lift_cross,lift_sub,positions,Site.normals]
  have d : ∀ j, 0 < scale j := by decide +kernel
  simp only [check,ax,ray]
  exact rescale_check (by norm_num) (fun j => by exact_mod_cast d j) s

assert_kernel_only check_closed
assert_kernel_only check_iff
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
