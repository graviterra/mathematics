import TetraStereo.Combinatorics.LeapPoseScalar
import TetraStereo.Combinatorics.UniversalPoseRelaxRead

/-! # Rescaling the relaxed normal predicate at the exact requested tolerance -/
namespace TetraStereo.Combinatorics.Universal.LeapPose
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def scale (R : ℝ) := Real.sqrt (R+1)
def toPoint (R : ℝ) (m : V) : Point := ⟨scale R*m 0,scale R*m 1,scale R*m 2⟩
def direction (R : ℝ) (P : Point) : V := !₂[P.x/scale R,P.y/scale R,P.z/scale R]

theorem ip (a m : V) : ⟪a,m⟫_ℝ = a 0*m 0 + a 1*m 1 + a 2*m 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem norm3 (a : V) : ‖a‖^2 = a 0^2 + a 1^2 + a 2^2 := by
  rw [← real_inner_self_eq_norm_sq,ip]
  ring

variable {R t : ℝ}

theorem unit_iff (h : 0 < R+1) (m : V) : ‖m‖^2 = 1 ↔ Sphere R (toPoint R m) := by
  have e : scale R^2 = R+1 := Real.sq_sqrt h.le
  rw [norm3]
  simp only [Sphere,toPoint,mul_pow,e]
  constructor
  · intro a; linarith only [congrArg (fun y : ℝ => (R+1)*y) a]
  intro a; apply mul_left_cancel₀ h.ne'; linarith only [a]

theorem rescale (h : 0 < R+1) (P : Point) : toPoint R (direction R P) = P := by
  have s : 0 < scale R := Real.sqrt_pos.mpr h
  cases P
  simp [toPoint,direction,mul_div_cancel₀ _ s.ne']

theorem accepts_iff (h : 0 < R+1) (t : ℝ) (a r m : V) (ha : a ≠ 0) :
    Pose.Relax.Accepts a (fun _ => r) m (1/(R+1)) t false ↔
    Sphere R (toPoint R m) ∧ (scale R*⟪a,m⟫_ℝ)^2 ≤ ‖a‖^2 ∧
      0 < scale R*⟪m,r⟫_ℝ ∧ t*(R+1)*‖r‖^2 ≤ (scale R*⟪m,r⟫_ℝ)^2 := by
  have s : 0 < scale R := Real.sqrt_pos.mpr h
  have e : scale R^2 = R+1 := Real.sq_sqrt h.le
  simp only [Pose.Relax.Accepts,ha,ne_eq,not_false_eq_true,true_and,unit_iff h,
    Bool.false_eq_true,if_false,forall_const,mul_pow,e,mul_pos_iff_of_pos_left s]
  refine and_congr_right fun _ => and_congr ?_ (and_congr_right fun _ => ?_)
  · rw [one_div,le_inv_mul_iff₀ h]
  rw [mul_comm t (R+1),mul_assoc,mul_le_mul_iff_right₀ h]

assert_kernel_only unit_iff
assert_kernel_only rescale
assert_kernel_only accepts_iff
end
end TetraStereo.Combinatorics.Universal.LeapPose
