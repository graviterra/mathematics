import TetraStereo.Combinatorics.GridMetricCone
import Mathlib.NumberTheory.Real.Irrational

/-! # Why the closed sum uses an outer infimum

A pair of opposite one-point laws suffices. Their sum is exactly zero,
but a bare rational grid cannot reach it when the score is irrational.
-/
namespace Graviterra.GridMetric
open MeasureTheory Set Replication
noncomputable section
variable {L : Type*} [CompleteLattice L] {R : Rank L} (G : Geometry R)

def constant (a : ℝ) : Flag R :=
  ofScore (μ := Measure.dirac a) R (fun t => if t ≤ a then ⊤ else ⊥)
    (by intro p q h; dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | linarith)
    (fun _ => a) measurable_const (memLp_const a)
    (by intro t; by_cases e : t ≤ a <;> simp [e,G.top,G.bot])

def rawZero (A B : Flag R) :=
  ⨆ p : ℚ, ⨆ q : ℚ, ⨆ _ : 0 ≤ p+q, A.cut p ⊓ B.cut q

theorem boundary {a : ℝ} (ha : Irrational a) :
    R.r (rawZero (constant G a) (constant G (-a))) = 0 ∧
    R.r ((plus G (constant G a) (constant G (-a))).cut 0) = 1 := by
  have lo : rawZero (constant G a) (constant G (-a)) = ⊥ := by
    refine eq_bot_iff.mpr (iSup_le fun p => iSup_le fun q => iSup_le fun e => ?_)
    have f : (0:ℝ) ≤ (p:ℝ)+q := by exact_mod_cast e
    change (if (p:ℝ) ≤ a then ⊤ else ⊥) ⊓ (if (q:ℝ) ≤ -a then ⊤ else ⊥) ≤ (⊥ : L)
    split_ifs with b c
    · exact False.elim (ha ⟨p,by linarith⟩)
    · exact inf_le_right
    · exact inf_le_left
    · exact inf_le_left
  have hi : (plus G (constant G a) (constant G (-a))).cut 0 = ⊤ := by
    refine eq_top_iff.mpr (le_trans ?_ (sumCut_lower (constant G a).anti
      (constant G (-a)).anti 0 a))
    change (⊤ : L) ≤ (if a ≤ a then ⊤ else ⊥) ⊓ (if 0-a ≤ -a then ⊤ else ⊥)
    simp
  rw [lo,hi]
  exact ⟨G.bot,G.top⟩

theorem exampleRootTwo :
    R.r (rawZero (constant G (Real.sqrt 2)) (constant G (-Real.sqrt 2))) = 0 ∧
    R.r ((plus G (constant G (Real.sqrt 2)) (constant G (-Real.sqrt 2))).cut 0) = 1 :=
  boundary G irrational_sqrt_two

#print axioms exampleRootTwo
end
end Graviterra.GridMetric

