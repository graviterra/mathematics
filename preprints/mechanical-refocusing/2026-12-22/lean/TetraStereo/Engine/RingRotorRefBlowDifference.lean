import TetraStereo.KernelOnly
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Second differences along three rays

Subtracting the two copies of the central ray cancels the translation
and all mixed terms at order two. The target can be an operator space.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Asymptotics
open scoped Topology

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : E → Y}

private theorem ray_deriv (hB : Differentiable ℝ B) (v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => B (t • v)) (fderiv ℝ B (s • v) v) s := by
  have h : HasDerivAt (fun t : ℝ => t • v) v s := by
    simpa using (hasDerivAt_id' s).smul_const v
  exact (hB _).hasFDerivAt.comp_hasDerivAt s h

/-- The base point and the increment both move at scale s.
Only the increment appears in the quadratic coefficient. -/
theorem shifted_second_remainder (hB : ContDiff ℝ 2 B) (x u : E) :
    (fun s : ℝ => B (s • (x + u)) + B (s • (x - u)) - (B (s • x) + B (s • x)) -
      (s^2) • fderiv ℝ (fderiv ℝ B) 0 u u) =o[𝓝 0] fun s => s^2 := by
  let A := fderiv ℝ (fderiv ℝ B) 0 u u
  let R (v : E) (s : ℝ) := fderiv ℝ B (s • v) v
  let D (s : ℝ) := R (x+u) s + R (x-u) s - (R x s + R x s) - s • (A + A)
  let F (s : ℝ) := B (s • (x+u)) + B (s • (x-u)) - (B (s • x) + B (s • x)) - (s^2) • A
  have dB := hB.differentiable (by decide)
  have dR (v : E) : HasDerivAt (R v) (fderiv ℝ (fderiv ℝ B) 0 v v) 0 := by
    have h : ContDiff ℝ 1 (fderiv ℝ B) := hB.fderiv_right (by norm_num)
    simpa only [R,zero_smul,map_zero,add_zero] using
      (ray_deriv (h.differentiable one_ne_zero) v 0).clm_apply (hasDerivAt_const (0:ℝ) v)
  have dD : HasDerivAt D 0 0 := by
    have c : HasDerivAt (fun s : ℝ => s • (A + A)) (A + A) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (A + A)
    convert (((dR (x+u)).add (dR (x-u))).sub ((dR x).add (dR x))).sub c using 1
    simp only [A,map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
    abel
  have hD : D 0 = 0 := by
    simp only [D,R,zero_smul,map_add,map_sub]
    abel
  have dF (s : ℝ) : HasDerivAt F (D s) s := by
    have c : HasDerivAt (fun t : ℝ => (t^2) • A) (s • (A + A)) s := by
      simpa [two_mul,add_smul,smul_add] using (hasDerivAt_pow 2 s).smul_const A
    have r := ray_deriv dB
    exact (((r (x+u) s).add (r (x-u) s)).sub ((r x s).add (r x s))).sub c
  have h := convex_univ.isLittleO_pow_succ_real (f := F) (f' := D) (n := 1)
    (mem_univ (0:ℝ)) (fun s _ => (dF s).hasDerivWithinAt)
    (by simpa only [nhdsWithin_univ,sub_zero,pow_one,hD,smul_zero] using
      hasDerivAt_iff_isLittleO.mp dD)
  have hF : F 0 = 0 := by simp [F]
  simpa only [nhdsWithin_univ,hF,sub_zero,one_add_one_eq_two] using h

/-- Two-sided convergence in the target norm, without a pointwise
regularity condition on any subsequent test vector. -/
theorem shifted_second_limit (hB : ContDiff ℝ 2 B) (x u : E) :
    Tendsto (fun s : ℝ => (s^2)⁻¹ •
      (B (s • (x + u)) + B (s • (x - u)) - (B (s • x) + B (s • x))))
      (𝓝[≠] 0) (𝓝 (fderiv ℝ (fderiv ℝ B) 0 u u)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h := (shifted_second_remainder hB x u).mono
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply h.tendsto_inv_smul_nhds_zero.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [smul_sub,inv_smul_smul₀ (pow_ne_zero 2 hs')]

assert_kernel_only shifted_second_remainder
assert_kernel_only shifted_second_limit

end TetraStereo.Engine.RingSaddle.Passage
end
