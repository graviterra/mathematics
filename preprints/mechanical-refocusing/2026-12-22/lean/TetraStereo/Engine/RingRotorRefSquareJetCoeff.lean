import TetraStereo.KernelOnly
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Recovering full phase jets from an analytic difference estimate

A general power series need not have symmetric coefficients. A bound on the
function kills the lower homogeneous polynomials on the diagonal. Taking
their full derivatives recovers precisely the symmetrizations that occur
in the derivatives of the original maps.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Asymptotics
open scoped Topology

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : E → Y} {m n : ℕ}

omit [NormedSpace ℝ E] in
/-- Lowering a power on the right of a bound at zero. -/
theorem jet_norm_pow_mono (h : m ≤ n) :
    (fun z : E => ‖z‖ ^ n) =O[𝓝 0] fun z => ‖z‖ ^ m := by
  rcases h.eq_or_lt with rfl | h
  · exact isBigO_refl _ _
  · exact (isLittleO_norm_pow_norm_pow h).isBigO

/-- An order-`n` bound kills the homogeneous terms of degrees below `n`. -/
theorem jet_diagonal_zero {p : FormalMultilinearSeries ℝ E Y}
    (hp : HasFPowerSeriesAt f p 0) (hf : f =O[𝓝 0] fun z => ‖z‖ ^ n)
    (i : ℕ) (hi : i < n) : ∀ z : E, p i (fun _ => z) = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hs : p.partialSum (i + 1) = fun z => p i (fun _ => z) := by
      funext z
      refine Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_self i)) ?_
      intro j hj hji
      have hj' : j < i := (Finset.mem_range_succ_iff.mp hj).lt_of_ne hji
      exact ih j hj' (hj'.trans hi) z
    have hr := hp.isBigO_sub_partialSum_pow (i + 1)
    simp only [zero_add, hs] at hr
    have hd : (fun z => p i (fun _ => z)) =O[𝓝 0] fun z => ‖z‖ ^ (i + 1) :=
      ((hf.trans (jet_norm_pow_mono hi)).sub hr).congr_left fun z => sub_sub_cancel _ _
    exact hd.continuousMultilinearMap_apply_eq_zero

/-- Analytic maps differing by order `n` have identical full derivatives
through every degree strictly below `n`, including degree zero. -/
theorem analytic_jet_eq_of_isBigO (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (hd : (fun z => f z - g z) =O[𝓝 0] fun z => ‖z‖ ^ n) (i : ℕ) (hi : i < n) :
    iteratedFDeriv ℝ i f 0 = iteratedFDeriv ℝ i g 0 := by
  obtain ⟨p, rp, hp⟩ := hf 0 (mem_univ _)
  obtain ⟨q, rq, hq⟩ := hg 0 (mem_univ _)
  have h := jet_diagonal_zero (hp.hasFPowerSeriesAt.sub hq.hasFPowerSeriesAt) hd i hi
  have he : (fun z => p i (fun _ => z)) = fun z => q i (fun _ => z) := by
    funext z
    exact sub_eq_zero.mp (h z)
  ext v
  rw [hp.iteratedFDeriv_eq_sum hf.analyticOn, hq.iteratedFDeriv_eq_sum hg.analyticOn,
    ← (p i).iteratedFDeriv_comp_diagonal 0 v, ← (q i).iteratedFDeriv_comp_diagonal 0 v, he]

assert_kernel_only jet_norm_pow_mono
assert_kernel_only jet_diagonal_zero
assert_kernel_only analytic_jet_eq_of_isBigO

end TetraStereo.Engine.RingSaddle.Passage
end
