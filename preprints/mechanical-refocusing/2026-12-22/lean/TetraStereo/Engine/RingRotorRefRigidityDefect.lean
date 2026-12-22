import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeMean

/-! # Energy comparison with an exact signed remainder -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {F : X → X} {U V : X → ℝ} {τ ν E : ℝ}

open scoped symmDiff

/-- At equal volumes and energies, the signed potential error on the first
sublevel is exactly the cost of the mismatch of the two sublevels. -/
theorem defect (cu : Continuous U) (cv : Continuous V)
    (bu : Bound U τ) (bv : Bound V τ) (ht : 0 < τ)
    (m : volume (shell U E) = volume (shell V E))
    (e : (∫ z in shell U E, H U z) = ∫ z in shell V E, H V z) :
    (∫ z in shell U E, (V z.1 - U z.1)) =
      ∫ z in shell U E ∆ shell V E, |H V z - E| := by
  have mu : MeasurableSet (shell U E) :=
    (isOpen_lt (H_cont cu) (continuous_const (y := E))).measurableSet
  have mv : MeasurableSet (shell V E) :=
    (isOpen_lt (H_cont cv) (continuous_const (y := E))).measurableSet
  let g := fun z => H V z - E
  have cg : Continuous g := (H_cont cv).sub continuous_const
  have p : (shell U E ∆ shell V E).indicator (fun z => |H V z - E|) =
      fun z => (shell U E).indicator g z - (shell V E).indicator g z := by
    funext z
    by_cases x : z ∈ shell U E <;> by_cases y : z ∈ shell V E
    · simp [indicator,mem_symmDiff,x,y]
    · have l : 0 ≤ H V z - E := sub_nonneg.mpr (le_of_not_gt y)
      simp [indicator,mem_symmDiff,x,y,abs_of_nonneg l,g]
    · have l : H V z - E ≤ 0 := sub_nonpos.mpr (le_of_lt y)
      simp [indicator,mem_symmDiff,x,y,abs_of_nonpos l,g]
    · simp [indicator,mem_symmDiff,x,y]
  have r : (fun z : X × X => V z.1 - U z.1) = fun z => H V z - H U z := by
    funext z
    simp [H]
  rw [← integral_indicator (mu.symmDiff mv),p,
    integral_sub ((bu.integrable ht E cg).integrable_indicator mu)
      ((bv.integrable ht E cg).integrable_indicator mv),
    integral_indicator mu,integral_indicator mv,r]
  unfold g
  rw [integral_sub (bu.integrable ht E (H_cont cv)) (bu.integrable ht E (H_cont cu)),
    integral_sub (bu.integrable ht E (H_cont cv)) (bu.integrable ht E continuous_const),
    integral_sub (bv.integrable ht E (H_cont cv)) (bv.integrable ht E continuous_const),
    setIntegral_const,setIntegral_const,e,measureReal_def,measureReal_def,m]
  ring

assert_kernel_only defect

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
