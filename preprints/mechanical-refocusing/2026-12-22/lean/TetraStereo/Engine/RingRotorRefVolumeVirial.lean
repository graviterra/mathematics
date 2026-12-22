import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeMomentum

/-!
# An exact momentum integral from a differentiable supporting bound
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {V : X → ℝ} {τ E : ℝ}
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem minimum_dilation {n : ℕ} {A B : ℝ}
    (e : ∀ s : ℝ, 0 < s → A + (1-s^2)/2 * B ≤ (s^n)⁻¹ * A) : B = n*A := by
  let r := fun s : ℝ => (s^n)⁻¹ * A - (A + (1-s^2)/2 * B)
  have m : IsLocalMin r 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with s hs
    simpa [r] using sub_nonneg.mpr (e s hs)
  have d := (hasDerivAt_id' (1:ℝ)).pow n
  have p := ((d.inv (by simp)).mul_const A)
  have q := (((((hasDerivAt_id' (1:ℝ)).pow 2).const_sub 1).div_const 2).mul_const B).const_add A
  have eq := m.hasDerivAt_eq_zero (p.sub q)
  norm_num at eq
  linarith

theorem Bound.momentum (b : Bound V τ) (ht : 0 < τ) (c : Continuous V) (E : ℝ) :
    (∫ z in shell V E, ‖z.2‖^2) = Module.finrank ℝ X * J V E := by
  apply minimum_dilation
  intro s hs
  let f := fun z : X × X => (E-H V z)+(1-s^2)/2 * ‖z.2‖^2
  have cf : Continuous f :=
    (continuous_const.sub (H_cont c)).add (continuous_const.mul (continuous_snd.norm.pow _))
  have cmp : (shell V E).indicator f ≤ fun z => gap V E (dilate s z) := by
    intro z
    by_cases h : z ∈ shell V E
    · rw [indicator_of_mem h]
      apply le_trans _ (le_max_left _ _)
      unfold f H kinetic dilate
      simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      exact le_of_eq (by ring)
    rw [indicator_of_notMem h]
    exact le_max_right _ _
  have u := integral_mono
    ((integrable_indicator_iff (shell_measurable c E)).mpr (b.integrable ht E cf))
    (b.dilate_integrable ht c E hs) cmp
  rw [integral_indicator (shell_measurable c E), b.dilate_integral ht c E hs] at u
  refine le_trans ?_ u
  unfold f
  rw [integral_add (b.integrable ht E (continuous_const.sub (H_cont c)))
    (b.integrable ht E (g := fun z => (1-s^2)/2 * ‖z.2‖^2)
      (continuous_const.mul (continuous_snd.norm.pow _))),
    integral_const_mul,J,gap_eq,integral_indicator (shell_measurable c E)]

assert_kernel_only minimum_dilation
assert_kernel_only Bound.momentum



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
