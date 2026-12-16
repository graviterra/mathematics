import TetraStereo.Combinatorics.UniversalOrbitChainMeasure
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace TetraStereo.Combinatorics.Universal.Collision
open Filter Topology
open scoped InnerProductSpace
noncomputable section

/-! Symmetric curves on a finite product of spheres. Each component
uses its own normalization, while the product of the two coefficients
is exactly t for every component, including those of zero velocity. -/

abbrev Axis (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Pose (I : Type) (d : ℕ) := I → Axis d
abbrev Grid (I : Type) (d : ℕ) := I → Fin d → Fin d → ℝ

variable {d : ℕ} {I : Type}

def Units (p : Pose I d) := ∀ i, ‖p i‖ = 1
def Tangent (p v : Pose I d) := ∀ i, ⟪p i,v i⟫_ℝ = 0

def projector (p : Pose I d) : Grid I d := fun i j k => p i j * p i k

def variation (p v : Pose I d) : Grid I d :=
  fun i j k => p i j * v i k + v i j * p i k

def radial (v : Axis d) (t : ℝ) : ℝ := √((1 + √(1-4*‖v‖^2*t^2))/2)
def speed (v : Axis d) (t : ℝ) : ℝ := t / radial v t
def curve (p v : Pose I d) (t : ℝ) : Pose I d :=
  fun i => radial (v i) t • p i + speed (v i) t • v i

theorem radial_pos (v : Axis d) (t : ℝ) : 0 < radial v t := by
  unfold radial
  positivity

theorem uniform (v : Axis d) (t : ℝ) : radial v t * speed v t = t :=
  mul_div_cancel₀ _ (radial_pos v t).ne'

@[simp] theorem radial_zero (v : Axis d) : radial v 0 = 1 := by
  norm_num [radial]

@[simp] theorem speed_zero (v : Axis d) : speed v 0 = 0 := by simp [speed]

@[simp] theorem curve_zero (p v : Pose I d) : curve p v 0 = p := by
  funext i
  simp [curve]

@[simp] theorem radial_neg (v : Axis d) (t : ℝ) : radial v (-t) = radial v t := by
  simp [radial]

@[simp] theorem speed_neg (v : Axis d) (t : ℝ) : speed v (-t) = -speed v t := by
  simp [speed,neg_div]

theorem continuous_curve (p v : Pose I d) : Continuous (curve p v) := by
  have r (i) : Continuous (radial (v i)) := by unfold radial; fun_prop
  have s (i) : Continuous (speed (v i)) := continuous_id.div (r i) fun _ => (radial_pos _ _).ne'
  exact continuous_pi fun i => ((r i).smul continuous_const).add ((s i).smul continuous_const)

theorem radial_coeff (v : Axis d) (t : ℝ) (ht : 4*‖v‖^2*t^2 ≤ 1) :
    radial v t ^2 + speed v t ^2 * ‖v‖^2 = 1 := by
  have hr : radial v t ^2 = (1+√(1-4*‖v‖^2*t^2))/2 := Real.sq_sqrt (by positivity)
  have h := Real.sq_sqrt (sub_nonneg.mpr ht)
  have he : radial v t ^2 * radial v t ^2 + t^2 * ‖v‖^2 = radial v t ^2 := by
    rw [hr]
    linear_combination h / 4
  apply mul_left_cancel₀ (sq_pos_of_pos (radial_pos v t)).ne'
  rw [mul_add,← mul_assoc _ (speed v t ^2),← mul_pow _ (speed v t),uniform,mul_one]
  exact he

theorem curve_unit {p v : Pose I d} (hp : Units p) (hv : Tangent p v) (i : I)
    (t : ℝ) (ht : 4*‖v i‖^2*t^2 ≤ 1) : ‖curve p v t i‖ = 1 := by
  have h : ‖curve p v t i‖^2 = 1 := by
    rw [curve,norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,
      real_inner_smul_right,hv i,hp i,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_one,mul_zero,mul_zero,mul_zero,add_zero,mul_pow,sq_abs,sq_abs]
    exact radial_coeff _ _ ht
  nlinarith [norm_nonneg (curve p v t i)]

theorem unit_interval [Fintype I] {p v : Pose I d} (hp : Units p) (hv : Tangent p v) :
    ∀ᶠ t : ℝ in 𝓝 0, Units (curve p v t) ∧ Units (curve p v (-t)) := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 4*‖v i‖^2*t^2 < 1 := by
    apply eventually_all.mpr
    intro i
    exact (show ContinuousAt (fun t : ℝ => 4*‖v i‖^2*t^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [h] with t ht
  exact ⟨fun i => curve_unit hp hv i t (ht i).le,
    fun i => curve_unit hp hv i (-t) (by rw [neg_sq]; exact (ht i).le)⟩

theorem distinct {p v : Pose I d} (hv : v ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    curve p v t ≠ curve p v (-t) := by
  intro h
  apply hv
  funext i
  have e := congrFun h i
  simp only [curve,radial_neg,speed_neg,neg_smul,add_right_inj] at e
  have z : speed (v i) t • v i = 0 := by
    have hz : (2:ℝ) • (speed (v i) t • v i) = 0 := by rw [two_smul,← sub_neg_eq_add,← e,sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact (smul_eq_zero.mp z).resolve_left (div_ne_zero ht (radial_pos _ _).ne')

theorem exact_secant (p v : Pose I d) (t : ℝ) :
    projector (curve p v t) - projector (curve p v (-t)) = (2*t) • variation p v := by
  funext i j k
  simp only [projector,curve,variation,Pi.sub_apply,Pi.smul_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,radial_neg,speed_neg]
  linear_combination 2 * (p i j * v i k + v i j * p i k) * uniform (v i) t

assert_kernel_only continuous_curve
assert_kernel_only unit_interval
assert_kernel_only distinct
assert_kernel_only exact_secant

end
end TetraStereo.Combinatorics.Universal.Collision
