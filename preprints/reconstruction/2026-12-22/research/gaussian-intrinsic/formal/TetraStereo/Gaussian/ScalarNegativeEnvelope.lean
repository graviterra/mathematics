import TetraStereo.Gaussian.ScalarNegativeRows
import TetraStereo.Gaussian.ScalarNegativeDual
import TetraStereo.Gaussian.ScalarNegativeUniversal

/-!
# Graviterra — a second intrinsic curve for downward variations

All tests in this definition take place on the original diagram.
Every perfect pairing computes the same curve by taking the adjoint
and the opposite diagram. Existence of the circle pairing makes this
description and the two directional estimates unconditional in the
class of rational arithmetic systems.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {D : Old (Space S)}
  {X U : Space S →+ Space S} {Y : Space T →+ Space T}
  {q a : ℝ} {n : ℕ} {t : ℝ}

def tests (D : Old (Space S)) (X : Space S →+ Space S) (q : ℝ) : Set ℝ := {v |
  v = 0 ∨ ∃ (n : ℕ) (t : ℝ) (A : Set (Index (n+1) Unit → Space S)),
    t ∈ Icc (0:ℝ) 1 ∧ q = (n:ℝ)+1+t ∧ D.has A ∧ v = revenue X t A}

def rowCurve (D : Old (Space S)) (X : Space S →+ Space S) (q : ℝ) :=
  sSup (tests D X q)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  [Module ℚ (Space T)] (hb : Perfect b) (hc : Perfect b.flip)
  (hy : (ambient T).alg.has (ScalarTerms.graph Y)) (h : Adjoint b X Y)

include hd cl l hx keep hb hc hy h

theorem row_upper_opposite (ht : t ∈ Icc (0:ℝ) 1) :
    History.curve (opposite hd hb hc l) Y ((n:ℝ)+1+t) ≤ a ↔
      ∀ A : Set (Index (n+1) Unit → Space S), D.has A → revenue X t A ≤ a := by
  have he : InAmbient (ambient T) (opposite hd hb hc l) := inside hd hb hc l
  have ce : ScalarGenerated.Closed (ambient T) (opposite hd hb hc l) := closed hd hb hc l cl
  have ky : Preserves (opposite hd hb hc l) Y := preserve he hb hc (backward hd hb hc l) h keep
  rw [History.upper_iff he ce hy ky ht]
  refine ⟨fun m A ha => ?_,fun m R hr => ?_⟩
  · rw [← identity hb h hx hy (hd ha)]
    exact m _ (forward hd hb hc l ha)
  obtain ⟨A,ha,rfl⟩ := witness hr
  rw [identity hb h hx hy (hd ha)]
  exact m _ ha

theorem row_eq_opposite :
    rowCurve D X = History.curve (opposite hd hb hc l) Y := by
  funext x
  have he : InAmbient (ambient T) (opposite hd hb hc l) := inside hd hb hc l
  have ce : ScalarGenerated.Closed (ambient T) (opposite hd hb hc l) := closed hd hb hc l cl
  have ky : Preserves (opposite hd hb hc l) Y := preserve he hb hc (backward hd hb hc l) h keep
  have bound : ∀ v ∈ tests D X x, v ≤ History.curve (opposite hd hb hc l) Y x := by
    rintro _ (rfl|⟨m,s,A,hs,rfl,ha,rfl⟩)
    · exact History.curve_nonneg he ce ky _
    exact (row_upper_opposite hd cl l hx keep hb hc hy h hs).mp le_rfl A ha
  refine le_antisymm (csSup_le ⟨0,.inl rfl⟩ bound) ?_
  have inc : ∀ v ∈ tests D X x, v ≤ rowCurve D X x := fun _ hv =>
    le_csSup ⟨_,fun _ => bound _⟩ hv
  rcases le_total x 1 with e|e
  · rw [History.vanish he ce ky x e]
    exact inc _ (.inl rfl)
  obtain ⟨m,s,hs,rfl⟩ := History.split_length e
  apply (row_upper_opposite hd cl l hx keep hb hc hy h hs).mpr
  exact fun A ha => inc _ (.inr ⟨m,s,A,hs,rfl,ha,rfl⟩)

omit hb hc hy h [Module ℚ (Space T)]
open Grid

theorem row_upper (ht : t ∈ Icc (0:ℝ) 1) :
    rowCurve D X ((n:ℝ)+1+t) ≤ a ↔
    ∀ A : Set (Index (n+1) Unit → Space S), D.has A → revenue X t A ≤ a := by
  obtain ⟨Y,hy,h⟩ := adjoint (universal_perfect S) hx
  rw [row_eq_opposite hd cl l hx keep (universal_perfect S) (universal_reverse S) hy h]
  exact row_upper_opposite hd cl l hx keep (universal_perfect S) (universal_reverse S) hy h ht

variable (hu : Admissible D U)
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
include hu

theorem decline (hp : D.has P) (i o : J → I) (k : K → I) (hq : 1 ≤ q) :
    q * (score (ranked S) P i o k U - score (ranked S) P i o k X) ≤
      rank (select i '' P) + Fintype.card K * rowCurve D X q := by
  obtain ⟨Y,hy,h⟩ := adjoint (universal_perfect S) hx
  rw [row_eq_opposite hd cl l hx keep (universal_perfect S) (universal_reverse S) hy h]
  exact dual_bound hd cl l hu hx keep (universal_perfect S) (universal_reverse S) hy h hp i o k hq

theorem absolute (hp : D.has P) (i o : J → I) (k : K → I) (hq : 1 ≤ q) :
    q * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) + min (Fintype.card J * History.curve D X q)
        (Fintype.card K * max (History.curve D X q) (rowCurve D X q)) := by
  obtain ⟨Y,hy,h⟩ := adjoint (universal_perfect S) hx
  rw [row_eq_opposite hd cl l hx keep (universal_perfect S) (universal_reverse S) hy h]
  exact actual hd cl l hu hx keep (universal_perfect S) (universal_reverse S) hy h hp i o k hq

#print axioms row_upper_opposite
#print axioms row_eq_opposite
#print axioms row_upper
#print axioms decline
#print axioms absolute

end Graviterra.ScalarIteration.Negative
end
