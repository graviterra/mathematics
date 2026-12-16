import TetraStereo.Combinatorics.LeapAdaptiveResults
import TetraStereo.Combinatorics.UniversalRecoverDefectBridge

/-! # Predicting all exchanges from the heights of an ideal registered ring -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open UniversalStereo HexagonStrip HexagonCage Defect
open Choice Choice.Orbit Choice.Orbit.Exchange Choice.Orbit.Exchange.Bands
open Choice.Orbit.Exchange.Bands.UnitRing

noncomputable def signs (y : XYZ (Site 210) → ℝ) (i : ℕ) : Bool :=
  decide (0 < decode y (↑i,true) 2)

variable {p : ℕ} {x : ℕ → Bool}

theorem reading_eq (h : PrimeWord 210 p x) :
    signs (shape (register 210 x) 1) = x := by
  funext i
  have hp : x ((i : ZMod 210).val) = x i := by
    rw [ZMod.val_natCast,h.2.2.1 (i % 210),Nat.mod_mod_of_dvd _ h.2.1,← h.2.2.1 i]
  change decide (0 < altitude (register 210 x) ((i : ZMod 210),true)) = x i
  rw [ZMod.val_natCast] at hp
  cases e : x i <;> norm_num [altitude,register,hp,e]

/-- Even if one reported height sign is wrong, the output characterizes
all attainable cyclic exchanges from the original placement. -/
theorem all_exchanges (h : PrimeWord 210 p x) :
    let y := shape (register 210 x) 1
    y ∈ admissible 210 ∧
      ∀ e q, Path (signs y) tolerant e q → e ≤ 1 →
        q = p ∧ ∀ k : ℕ, Moves (marking 210) (admissible 210) y (step 210 ^ k) ↔ q ∣ k := by
  obtain ⟨valid,acts⟩ := realization (by decide : 3 ≤ 210) h
  refine ⟨valid, ?_⟩
  intro e q path le
  rw [reading_eq h] at path
  have eq := as_readings tolerant_solves p x h _ _ path le
  exact ⟨eq,eq.symm ▸ acts⟩

assert_kernel_only reading_eq
assert_kernel_only all_exchanges
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
