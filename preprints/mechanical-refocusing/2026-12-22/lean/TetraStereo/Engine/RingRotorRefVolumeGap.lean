import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeMean

/-!
# Energy deficits and a supporting line at every level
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

def gap (V : X → ℝ) (E : ℝ) (z : X × X) := max (E - H V z) 0

def J (V : X → ℝ) (E : ℝ) := ∫ z, gap V E z

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [InnerProductSpace ℝ X] in
theorem gap_cont (c : Continuous V) (E : ℝ) : Continuous (gap V E) :=
  (continuous_const.sub (H_cont c)).max continuous_const

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [InnerProductSpace ℝ X] in
theorem gap_eq (V : X → ℝ) (E : ℝ) :
    gap V E = (shell V E).indicator (fun z => E-H V z) := by
  funext z
  by_cases h : z ∈ shell V E
  · rw [indicator_of_mem h,gap,max_eq_left (sub_nonneg.mpr (show H V z < E from h).le)]
  rw [indicator_of_notMem h,gap,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

theorem shell_measurable (c : Continuous V) (E : ℝ) : MeasurableSet (shell V E) :=
  (isOpen_lt (H_cont c) (continuous_const (y := E))).measurableSet

theorem Bound.gap_integrable (b : Bound V τ) (ht : 0 < τ) (c : Continuous V) (E : ℝ) :
    Integrable (gap V E) := by
  rw [gap_eq]
  exact (integrable_indicator_iff (shell_measurable c E)).mpr
    (b.integrable ht E (continuous_const.sub (H_cont c)))

theorem Bound.J_eq (b : Bound V τ) (ht : 0 < τ) (c : Continuous V) (E : ℝ) :
    J V E = E * volume.real (shell V E) - ∫ z in shell V E, H V z := by
  rw [J,gap_eq,integral_indicator (shell_measurable c E),
    integral_sub (b.integrable ht E continuous_const) (b.integrable ht E (H_cont c)),
    setIntegral_const,smul_eq_mul,mul_comm]

theorem Bound.support (b : Bound V τ) (ht : 0 < τ) (c : Continuous V)
    (E D : ℝ) : J V E + (D-E)*volume.real (shell V E) ≤ J V D := by
  have cmp : (shell V E).indicator (fun z => D-H V z) ≤ gap V D := by
    intro z
    by_cases h : z ∈ shell V E
    · rw [indicator_of_mem h]
      exact le_max_left _ _
    rw [indicator_of_notMem h]
    exact le_max_right _ _
  have u := integral_mono
    ((integrable_indicator_iff (shell_measurable c E)).mpr
      (b.integrable ht E (continuous_const.sub (H_cont c))))
    (b.gap_integrable ht c D) cmp
  rw [integral_indicator (shell_measurable c E),
    integral_sub (b.integrable ht E continuous_const) (b.integrable ht E (H_cont c)),
    setIntegral_const,smul_eq_mul] at u
  rw [b.J_eq ht c E]
  exact le_trans (le_of_eq (show _ = volume.real (shell V E) * D -
    ∫ z in shell V E, H V z by ring)) u

assert_kernel_only gap
assert_kernel_only J
assert_kernel_only gap_cont
assert_kernel_only gap_eq
assert_kernel_only shell_measurable
assert_kernel_only Bound.gap_integrable
assert_kernel_only Bound.J_eq
assert_kernel_only Bound.support



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
