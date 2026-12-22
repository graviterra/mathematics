import TetraStereo.Gaussian.ScalarNegativeOpposite
import TetraStereo.Gaussian.ScalarNegativeTransfer
import TetraStereo.Gaussian.ScalarNegativeBound

/-!
# Graviterra — two directional estimates from one duality

Given a pairing perfect in both directions, form the opposite diagram
and take the adjoint. Both the preservation and the avoidance hypotheses
transfer. The resulting loss bound holds simultaneously for all old
experiments, with a single dual curve independent of the experiment.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {D : Old (Space S)}
  {X U : Space S →+ Space S} {Y : Space T →+ Space T}
  [Module ℚ (Space S)] [Module ℚ (Space T)]
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  (hb : Perfect b) (hc : Perfect b.flip)

include hd cl l hu hx keep hb hc

theorem dual_bound (hy : (ambient T).alg.has (ScalarTerms.graph Y)) (h : Adjoint b X Y)
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
    (hp : D.has P) (i o : J → I) (k : K → I) {q : ℝ} (hq : 1 ≤ q) :
    q * (score (ranked S) P i o k U - score (ranked S) P i o k X) ≤
      rank (select i '' P) + Fintype.card K * History.curve (opposite hd hb hc l) Y q := by
  have e : InAmbient (ambient T) (opposite hd hb hc l) := inside hd hb hc l
  have c : ScalarGenerated.Closed (ambient T) (opposite hd hb hc l) := closed hd hb hc l cl
  have f := linear hd hb hc l
  have r : Reflect b.flip (opposite hd hb hc l) D := backward hd hb hc l
  obtain ⟨Z,hz,u⟩ := adjoint hb hu.graph
  exact fall i o k hd l hu.graph hx e c f (admissible hd cl e c f hu hz hb hc r u)
    hy (preserve e hb hc r h keep) hb (forward hd hb hc l) u h hq hp

theorem dual_operator :
    ∃ Y : Space T →+ Space T, (ambient T).alg.has (ScalarTerms.graph Y) ∧ Adjoint b X Y ∧
      Preserves (opposite hd hb hc l) Y ∧
      ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)},
        D.has P → ∀ i o : J → I, ∀ k : K → I, ∀ q, 1 ≤ q →
          q * (score (ranked S) P i o k U - score (ranked S) P i o k X) ≤
            rank (select i '' P) + Fintype.card K * History.curve (opposite hd hb hc l) Y q := by
  obtain ⟨Y,hy,h⟩ := adjoint hb hx
  refine ⟨Y,hy,h,preserve (inside hd hb hc l) hb hc (backward hd hb hc l) h keep,?_⟩
  intro I J K _ _ _ P hp i o k q hq
  exact dual_bound hd cl l hu hx keep hb hc hy h hp i o k hq

theorem actual (hy : (ambient T).alg.has (ScalarTerms.graph Y)) (h : Adjoint b X Y)
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
    (hp : D.has P) (i o : J → I) (k : K → I) {q : ℝ} (hq : 1 ≤ q) :
    q * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) + min (Fintype.card J * History.curve D X q)
        (Fintype.card K * max (History.curve D X q) (History.curve (opposite hd hb hc l) Y q)) := by
  rw [← min_add_add_left]
  refine le_min (History.observation_bound hd cl hx keep l hu hq hp i o k) ?_
  rcases le_total (score (ranked S) P i o k X) (score (ranked S) P i o k U) with g|g
  · rw [abs_of_nonpos (sub_nonpos.mpr g),neg_sub]
    exact (dual_bound hd cl l hu hx keep hb hc hy h hp i o k hq).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)))
  rw [abs_of_nonneg (sub_nonneg.mpr g)]
  exact (Signal.rise i o k hd cl l hu hx keep hq hp).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)))

#print axioms dual_bound
#print axioms dual_operator
#print axioms actual

end Graviterra.ScalarIteration.Negative
end
