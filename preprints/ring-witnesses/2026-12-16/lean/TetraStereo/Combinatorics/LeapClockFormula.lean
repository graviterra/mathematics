import TetraStereo.Combinatorics.LeapClockReadout
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The literal cost ratio and the observed undeleted threshold -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

theorem WitnessScale.eq {C D : ℕ → ℕ} {m : ℕ} (c : 0 < C m) (d : 0 < D m) :
    WitnessScale C D m =
      (1/2:ℝ) * ((C m : ℝ) / √(D m : ℝ)) ^ (1 / (m:ℝ)) := by
  have cp : 0 < (C m : ℝ) := by exact_mod_cast c
  have dp : 0 < (D m : ℝ) := by exact_mod_cast d
  rw [WitnessScale,Real.rpow_def_of_pos (by positivity),
    Real.log_div cp.ne' (Real.sqrt_pos_of_pos dp).ne',Real.log_sqrt dp.le]
  rw [show (log (C m : ℝ) - log (D m : ℝ) / 2) * (1 / (m:ℝ)) =
    log (C m : ℝ) / m - log (D m : ℝ) / (2*m) by ring]
  ring

theorem cost_positive {C q : ℕ → ℕ}
    (pr : ∀ i, (q i).Prime) (cost : ∀ᶠ m in atTop, C m = ∏ i ∈ Finset.range m, q i) :
    ∀ᶠ m in atTop, 0 < C m := by
  filter_upwards [cost] with m eq
  rw [eq]
  exact Finset.prod_pos fun i _ => (pr i).pos

theorem threshold_complete {M A : ℝ → ℝ} (base : Law (completeScore M) A)
    (interior : ∀ᶠ L in atTop, A L ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L => threshold ∅ M L - A L) atTop (𝓝 0) := by
  have e := (primes ∅).erasure_law base (threshold_balance ∅ M)
    (finite_density (finite_empty : (∅ : Set ℕ).Finite))
  apply e.congr'
  filter_upwards [interior] with L h
  rw [zero_div,add_zero,clip,min_eq_right h.2,max_eq_right h.1]

theorem observed_iff {M A : ℝ → ℝ} {S : Set ℕ} (base : Law (completeScore M) A)
    (interior : ∀ᶠ L in atTop, A L ∈ Icc (0:ℝ) 1) (d : ℝ) :
    Tendsto (fun L => threshold S M L - threshold ∅ M L) atTop (𝓝 d) ↔
    Tendsto (fun L => threshold S M L - A L) atTop (𝓝 d) := by
  have t := threshold_complete base interior
  constructor
  · intro h
    simpa only [sub_add_sub_cancel,add_zero] using h.add t
  intro h
  simpa only [sub_sub_sub_cancel_right,sub_zero] using h.sub t

end
assert_kernel_only WitnessScale.eq
assert_kernel_only cost_positive
assert_kernel_only threshold_complete
assert_kernel_only observed_iff
end TetraStereo.Combinatorics.Universal.Erasure
