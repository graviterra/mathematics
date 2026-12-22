import TetraStereo.Gaussian.ScalarNegativeCase
import TetraStereo.Gaussian.ScalarNegativeLaw

/-!
# Graviterra — distinct row and column measures on one Gaussian diagram

The original projected experiment forces a row value of at least two
at price four. The column bound of nine fifths therefore separates the
two intrinsic transforms and their representing measures.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Hat ScalarTerms ScalarTable ScalarIteration
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V Five u hu)]

local notation "X" => candidate u hu

theorem gap :
    History.curve (tests u hu).completed X 4 ≤ 9/5 ∧ 2 ≤ Negative.rowCurve (tests u hu).completed X 4 := by
  have h := Negative.decline (tests u hu).inside (tests u hu).closed (tests u hu).linear
    (candidate_graph u hu) (candidate_keeps u hu) (generic u hu)
    (experiment_old u hu) source target out (q := 4) (by norm_num)
  rw [Fintype.card_unit,Nat.cast_one,one_mul,reference_score,loss] at h
  exact ⟨ceiling u hu,by linarith only [h,input u hu]⟩

theorem different_measures :
    History.law (tests u hu).completed X (tests u hu).inside (tests u hu).closed (candidate_keeps u hu) ≠
    Negative.law (tests u hu).inside (tests u hu).closed (tests u hu).linear
      (candidate_graph u hu) (candidate_keeps u hu) := by
  intro e
  have a := (History.real_law (tests u hu).inside (tests u hu).closed (candidate_keeps u hu)).formula 4
  have b := (Negative.real_law (tests u hu).inside (tests u hu).closed (tests u hu).linear
    (candidate_graph u hu) (candidate_keeps u hu)).formula 4
  rw [e,← b] at a
  obtain ⟨m,n⟩ := gap u hu
  linarith only [m,n,a]

#print axioms gap
#print axioms different_measures

end Graviterra.Gaussian.Cycle.Fork
end
