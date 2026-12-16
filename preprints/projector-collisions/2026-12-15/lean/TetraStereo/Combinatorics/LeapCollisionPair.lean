import TetraStereo.Combinatorics.LeapCollisionDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace TetraStereo.Combinatorics.Universal.Collision
open Filter Topology
open scoped InnerProductSpace
noncomputable section

/-! An undetected tangent produces genuinely distinct projectors, even
if the size of its component varies from site to site. All pairs stay
inside any designated open neighborhood for small enough times. -/

variable {I : Type} {d : ℕ} {p v : Pose I d}

theorem variation_ne (hp : Units p) (hv : v ≠ 0) : variation p v ≠ 0 := by
  intro he
  apply hv
  funext i
  have ex : ∃ j, p i j ≠ 0 := by
    by_contra! h
    have h₀ : p i = 0 := by ext j; exact h j
    have e := hp i
    rw [h₀,norm_zero] at e
    exact zero_ne_one e
  obtain ⟨j,hj⟩ := ex
  have h (a b) : p i a * v i b + v i a * p i b = 0 :=
    congrFun (congrFun (congrFun he i) a) b
  have hz : v i j = 0 := (mul_eq_zero.mp (show p i j * v i j = 0 by
    linarith [h j j])).resolve_left hj
  ext k
  have g := h j k
  rw [hz,zero_mul,add_zero] at g
  exact (mul_eq_zero.mp g).resolve_left hj

theorem projectors_ne (hp : Units p) (hv : v ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    projector (curve p v t) ≠ projector (curve p v (-t)) := by
  intro h
  have z := (exact_secant p v t).symm.trans (sub_eq_zero.mpr h)
  exact (smul_ne_zero (mul_ne_zero two_ne_zero ht) (variation_ne hp hv)) z

theorem radial_deriv (u : Axis d) : HasDerivAt (radial u) 0 0 := by
  have d₂ : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).pow 2
  have h₁ := ((d₂.const_mul (4*‖u‖^2)).const_sub 1).sqrt (by norm_num)
  have h₂ := ((h₁.const_add 1).div_const 2).sqrt (by norm_num)
  simpa only [radial,mul_zero,neg_zero,zero_div] using h₂

theorem speed_deriv (u : Axis d) : HasDerivAt (speed u) 1 0 := by
  simpa only [speed,radial_zero,one_mul,zero_mul,sub_zero,one_pow,div_one] using
    (hasDerivAt_id' (0:ℝ)).fun_div (radial_deriv u) (radial_pos _ _).ne'

variable [Fintype I]

theorem curve_deriv (p v : Pose I d) : HasDerivAt (curve p v) v 0 := by
  apply hasFDerivAtFilter_pi'.mpr
  intro i
  have h : HasDerivAt (fun t => curve p v t i) (v i) 0 := by
    simpa only [curve,zero_smul,one_smul,zero_add] using
      (((radial_deriv (v i)).smul_const (p i)).add ((speed_deriv (v i)).smul_const (v i)))
  exact h

namespace Reading
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (M : Reading I d Y)

theorem collision (hp : Units p) (ht : Tangent p v) (hv : v ≠ 0)
    (hz : fderiv ℝ M.observe p v = 0) {U : Set (Pose I d)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      curve p v t ∈ U ∧ curve p v (-t) ∈ U ∧
      Units (curve p v t) ∧ Units (curve p v (-t)) ∧
      curve p v t ≠ curve p v (-t) ∧
      projector (curve p v t) ≠ projector (curve p v (-t)) ∧
      M.observe (curve p v t) = M.observe (curve p v (-t)) := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, curve p v t ∈ U :=
    (continuous_curve p v).continuousAt.preimage_mem_nhds (by rwa [curve_zero])
  have k : ∀ᶠ t : ℝ in 𝓝 0, curve p v (-t) ∈ U :=
    ((continuous_curve p v).comp continuous_neg).continuousAt.preimage_mem_nhds
      (by simp only [Function.comp_apply,neg_zero,curve_zero]; exact hU)
  filter_upwards [(h.and (k.and (unit_interval hp ht))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t h' ht'
  have ne := (show 0 < t from ht').ne'
  exact ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2,distinct hv ne,projectors_ne hp hv ne,
    sub_eq_zero.mp (by rw [M.secant,hz,smul_zero])⟩

end Reading

assert_kernel_only curve_deriv
assert_kernel_only projectors_ne
assert_kernel_only Reading.collision

end
end TetraStereo.Combinatorics.Universal.Collision
