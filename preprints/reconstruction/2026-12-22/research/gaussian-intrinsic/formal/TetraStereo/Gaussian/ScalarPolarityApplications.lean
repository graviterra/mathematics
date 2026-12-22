import TetraStereo.Gaussian.ScalarPolarityViews
import TetraStereo.Gaussian.ScalarNegativeRecovery

/-!
# Graviterra — one exact law for both directions of ordinary assignment

This applies to the largest observed family, the bare family, the shared
rational family and every closed rational diagram between shared and full.
The two independently optimized net readout variations have the same
maximum. The width in the raw score estimate can be taken to be the
smaller of the equation count and the displayed readout count.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Function Hat Shear ScalarTerms ScalarTable ScalarIteration ScalarChain

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {D : Old (V I u hu)} (s : Fold.View D) (z : Dyadic.Field2)

include s

theorem ordinary_law : Negative.rowCurve D (action I u hu z) =
    History.curve D (action I u hu z) := by
  exact view_law s (Dyadic.arithmetic (dyadic I u hu) z) ((experiment I u hu).keepC z)
    (Dyadic.arithmetic (dyadic I u hu) z) (ordinary I u hu z)

theorem ordinary_measure :
    Negative.law s.arithmetic s.closed s.linear (Dyadic.arithmetic (dyadic I u hu) z)
        (s.keeps ((experiment I u hu).keepC z)) =
      History.law D (action I u hu z) s.arithmetic s.closed
        (s.keeps ((experiment I u hu).keepC z)) := by
  have a := Negative.real_law s.arithmetic s.closed s.linear
    (Dyadic.arithmetic (dyadic I u hu) z) (s.keeps ((experiment I u hu).keepC z))
  change RealDegree.Represents _ (Negative.rowCurve D (action I u hu z)) at a
  rw [ordinary_law s z] at a
  exact a.unique (History.real_law _ _ _)

theorem bound {A J K : Type} [Fintype A] [Fintype J] [Fintype K]
    {P : Set (A → V I u hu)} (hp : D.has P) (i o : J → A) (k : K → A)
    {q : ℝ} (hq : 1 ≤ q) :
    q * |score (ranked (model I u hu)) P i o k (action I u hu z) -
      score (ranked (model I u hu)) P i o k (shear I u hu)| ≤
      rank (select i '' P) + min (Fintype.card J : ℝ) (Fintype.card K : ℝ) *
        History.curve D (action I u hu z) q := by
  have hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph (action I u hu z)) :=
    Dyadic.arithmetic (dyadic I u hu) z
  have a := Negative.absolute s.arithmetic s.closed s.linear hx
    (s.keeps ((experiment I u hu).keepC z)) s.admissible_shear hp i o k hq
  have h := History.curve_nonneg s.arithmetic s.closed (s.keeps ((experiment I u hu).keepC z)) q
  rw [ordinary_law s z,max_self] at a
  rw [min_mul_of_nonneg _ _ h]
  exact a

theorem exact_variation {q : ℝ} (hq : 1 ≤ q) (K : Type) [Fintype K] :
    IsGreatest {v : ℝ | ∃ F : Signal.Readout (model I u hu) K,
      Signal.Presents D F ∧ Signal.net D (shear I u hu) (action I u hu z) F q = v}
        (Fintype.card K * History.curve D (action I u hu z) q) ∧
    IsGreatest {v : ℝ | ∃ F : Signal.Readout (model I u hu) K,
      Signal.Presents D F ∧ Negative.net D (shear I u hu) (action I u hu z) F q = v}
        (Fintype.card K * History.curve D (action I u hu z) q) := by
  have hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph (action I u hu z)) :=
    Dyadic.arithmetic (dyadic I u hu) z
  have k : Preserves D (action I u hu z) := s.keeps ((experiment I u hu).keepC z)
  refine ⟨Signal.recovery s.arithmetic s.closed s.linear s.admissible_shear hx k hq K,?_⟩
  rw [← ordinary_law s z]
  exact Negative.recovery s.arithmetic s.closed s.linear s.admissible_shear hx k hq K

omit s

theorem observed_law :
    Negative.rowCurve (observed I u hu) (action I u hu z) =
      History.curve (observed I u hu) (action I u hu z) :=
  ordinary_law Fold.full_view z

theorem bare_law :
    Negative.rowCurve (bare I u hu) (action I u hu z) =
      History.curve (bare I u hu) (action I u hu z) :=
  ordinary_law Fold.bare_view z

#print axioms ordinary_law
#print axioms ordinary_measure
#print axioms bound
#print axioms exact_variation
#print axioms observed_law
#print axioms bare_law

end Graviterra.Gaussian.Polarity
end
