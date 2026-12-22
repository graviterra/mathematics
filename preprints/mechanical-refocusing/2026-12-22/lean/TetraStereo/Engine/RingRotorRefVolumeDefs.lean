import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportCoercive
import TetraStereo.Engine.RingRotorVolumeShell
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Hamiltonian and its bounded sublevels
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

def H (V : X → ℝ) (z : X × X) := kinetic z.2 + V z.1

def quadratic (F : X → X) (x : X) := -⟪fderiv ℝ F 0 x,x⟫_ℝ / 2

def Bound (V : X → ℝ) (τ : ℝ) : Prop := ∀ x, 4*‖x‖^2 ≤ τ^2*V x

omit [InnerProductSpace ℝ X] in
theorem H_cont (c : Continuous V) : Continuous (H V) := by
  unfold H kinetic
  fun_prop

theorem quadratic_cont (F : X → X) : Continuous (quadratic F) := by
  unfold quadratic
  fun_prop

omit [InnerProductSpace ℝ X] in
theorem Bound.nonneg (b : Bound V τ) (ht : 0 < τ) (x : X) : 0 ≤ V x :=
  nonneg_of_mul_nonneg_right (le_trans (by positivity) (b x)) (by positivity : 0 < τ^2)

omit [InnerProductSpace ℝ X] in
theorem Bound.H_nonneg (b : Bound V τ) (ht : 0 < τ) (z : X × X) : 0 ≤ H V z :=
  add_nonneg (by unfold kinetic; positivity) (b.nonneg ht _)

omit [InnerProductSpace ℝ X] in
theorem Bound.radius (b : Bound V τ) (ht : 0 < τ) {z : X × X} (hz : H V z < E) :
    ‖z‖ ≤ (τ^2 + 2)*|E| + 1 := by
  unfold H kinetic at hz
  have hp : V z.1 ≤ |E| := by linarith [sq_nonneg ‖z.2‖,le_abs_self E]
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · nlinarith only [sq_nonneg (‖z.1‖-1),abs_nonneg E,b z.1,
      mul_le_mul_of_nonneg_left hp (sq_nonneg τ)]
  nlinarith only [sq_nonneg (‖z.2‖-1),hz,le_abs_self E,b.nonneg ht z.1,
    mul_nonneg (sq_nonneg τ) (abs_nonneg E),abs_nonneg E]

omit [InnerProductSpace ℝ X] in
theorem Bound.bounded (b : Bound V τ) (ht : 0 < τ) (E : ℝ) :
    Bornology.IsBounded (shell V E) := by
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨(τ^2 + 2)*|E| + 1,fun z hz => ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact b.radius ht hz

theorem Bound.confined [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (b : Bound V τ) (ht : 0 < τ) : Confined V :=
  fun E => (b.bounded ht E).measure_lt_top.ne

assert_kernel_only H
assert_kernel_only quadratic
assert_kernel_only Bound
assert_kernel_only H_cont
assert_kernel_only quadratic_cont
assert_kernel_only Bound.nonneg
assert_kernel_only Bound.H_nonneg
assert_kernel_only Bound.radius
assert_kernel_only Bound.bounded
assert_kernel_only Bound.confined



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
