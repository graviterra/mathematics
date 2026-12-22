import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightTrace

/-! # A submersion onto the power sums of the internal spectrum -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Matrix
open scoped Topology

variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {n k : ℕ} {u : ι → σ → ℝ} {w : ι → ℝ} {a : Fin n → ι}

open scoped Matrix.Norms.Operator

def traceChart (u : ι → σ → ℝ) (a : Fin n → ι) (w : ι → ℝ)
    (x : Fin n → ℝ) (p : Fin n) :=
  powerSum (stiffness u w + weightOp (u ∘ a) x) p.val

theorem traceChart_diff : ContDiff ℝ 1 (traceChart u a w) :=
  contDiff_pi.mpr fun p =>
    (powerSum_diff p.val).comp (contDiff_const.add (weightOp (u ∘ a)).contDiff)

theorem traceChart_fderiv (x : Fin n → ℝ) :
    fderiv ℝ (traceChart u a w) 0 x = selected u a w *ᵥ x := by
  have d : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  have f := (traceChart_diff (u:=u) (a:=a) (w:=w)).differentiable one_ne_zero 0
  apply (f.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (zero_smul ℝ x).symm).unique
  apply hasDerivAt_pi.mpr
  intro p
  simp only [Function.comp_apply,traceChart,map_smul,selected,mulVec,of_apply,dotProduct]
  have g := powerSum_deriv (stiffness u w) (stiffness (u ∘ a) x) p.val
  rw [trace_weight] at g
  exact g

theorem traceChart_open (h : (selected u a w).det ≠ 0) :
    Filter.map (traceChart u a w) (𝓝 0) = 𝓝 (traceChart u a w 0) := by
  apply (traceChart_diff.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  intro y
  obtain ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)) y
  exact ⟨x,(traceChart_fderiv x).trans hx⟩

assert_kernel_only traceChart_diff
assert_kernel_only traceChart_fderiv
assert_kernel_only traceChart_open
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
