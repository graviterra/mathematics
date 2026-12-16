import TetraStereo.Combinatorics.LeapEventRecurrence
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The exact limiting ratio of readings to required distance -/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual

open Finset Sparse

open Filter Topology

theorem ratio_limit {n p q : ℕ} (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p) :
    Tendsto (fun d : ℕ => (minimum n d : ℝ) / (d : ℝ)) atTop
      (𝓝 (((p*q : ℕ) : ℝ) / ((p+q-2 : ℕ) : ℝ))) := by
  let g := p+q-2
  let a := p*q
  let c := (gap n p q*n+1)*g*a
  let x := (a : ℝ) / (g : ℝ)
  have gp : 0 < g := by unfold g; omega
  have gp' : 0 < (g : ℝ) := by exact_mod_cast gp
  have hi : Tendsto (fun d : ℕ => x + ((c : ℝ) / g) / d) atTop (𝓝 x) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := x)).add (tendsto_const_div_atTop_nhds_zero_nat ((c : ℝ) / g))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := x)) hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
    apply (div_le_div_iff₀ gp' dp).mpr
    rw [mul_comm (a : ℝ)]
    exact_mod_cast scale_lower hn top hp d
  filter_upwards [eventually_ge_atTop 1] with d hd
  have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  change (minimum n d : ℝ) / d ≤ (a : ℝ) / g + ((c : ℝ) / g) / d
  rw [div_le_iff₀ dp,add_mul,div_mul_cancel₀ _ dp.ne',div_mul_eq_mul_div,← add_div,
    le_div_iff₀ gp',mul_comm (a : ℝ)]
  exact_mod_cast (show minimum n d*g ≤ d*a+c from overhead hn top hp d)

assert_kernel_only ratio_limit

end TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual
