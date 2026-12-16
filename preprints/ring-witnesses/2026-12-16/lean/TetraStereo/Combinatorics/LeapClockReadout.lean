import TetraStereo.Combinatorics.LeapClockSignal

/-! # The observed first crossing for the surviving ensemble -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology Classical
noncomputable section

def completeScore (M : ℝ → ℝ) (L r : ℝ) :=
  L^2 / exp (L/2) * (Echo.signal univ r L - M L)

theorem complete_contrast (M : ℝ → ℝ) : FullContrast (completeScore M) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
  have v : (primes univ).tail L 0 = 0 := by simp [Clocks.tail]
  rw [completeScore,completeScore,mul_sub,mul_sub,
    ← Echo.loss_signal univ p,← Echo.loss_signal univ p,Clocks.loss,Clocks.loss,v]
  ring

/-- S lists the deleted primes. The crossing uses the active signal
at each window, with the same reference as the complete score. -/
theorem exists_crossing (S : Set ℕ) (M : ℝ → ℝ) (L : ℝ) :
    ∃ r, Crossing (fun r => Echo.signal Sᶜ r L - M L) r := by
  let T := {r : ℝ | r ∈ Icc (0:ℝ) 1 ∧ 0 ≤ Echo.signal Sᶜ r L - M L}
  by_cases ok : T.Nonempty
  · have cl : IsCompact T :=
      isCompact_Icc.inter_right (isClosed_le continuous_const
        ((Echo.continuous_signal Sᶜ L).sub continuous_const))
    obtain ⟨r,h⟩ := cl.exists_isLeast ok
    exact ⟨r,.inl h⟩
  exact ⟨1,.inr ⟨rfl,fun r hr => lt_of_not_ge fun b => ok ⟨r,hr,b⟩⟩⟩

def threshold (S : Set ℕ) (M : ℝ → ℝ) (L : ℝ) :=
  Classical.choose (exists_crossing S M L)

theorem threshold_crossing (S : Set ℕ) (M : ℝ → ℝ) (L : ℝ) :
    Crossing (fun r => Echo.signal Sᶜ r L - M L) (threshold S M L) :=
  Classical.choose_spec (exists_crossing S M L)

theorem threshold_balance (S : Set ℕ) (M : ℝ → ℝ) :
    ∀ᶠ L in atTop, Balance (fun r => completeScore M L r - (primes S).loss L r)
      (threshold S M L) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
  have h := (threshold_crossing S M L).balance
    ((Echo.continuous_signal Sᶜ L).sub continuous_const)
  have e (r) : completeScore M L r - (primes S).loss L r =
      L^2 / exp (L/2) * (Echo.signal Sᶜ r L - M L) := by
    rw [completeScore,Echo.loss_signal S p,Echo.signal_split S]
    ring
  refine ⟨h.1,?_,?_⟩
  · intro q
    simp only [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.2.1 q)
  intro q
  simp only [e]
  exact mul_nonneg (by positivity) (h.2.2 q)

end
assert_kernel_only complete_contrast
assert_kernel_only exists_crossing
assert_kernel_only threshold_crossing
assert_kernel_only threshold_balance
end TetraStereo.Combinatorics.Universal.Erasure
