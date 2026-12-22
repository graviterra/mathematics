import TetraStereo.Gaussian.ScalarNegativeDiagram

/-!
# Graviterra — the opposite closed rational diagram

Every old label is sent to its annihilator. The resulting family is
already a diagram. If the original one is closed, the opposite diagram
is closed too. The inverse correspondence is the reversed pairing.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {D : Old (Space S)}
  {I : Type} [Fintype I] {R : Set (I → Space T)}
  (hd : InAmbient (ambient S) D) (hb : Perfect b) (hc : Perfect b.flip)

include hd hb in
theorem named (hr : Dual b D R) : Named R := by
  obtain ⟨P,hp,rfl⟩ := witness hr
  exact hb.named (hd hp)

include hd hb hc in
theorem reverse (hr : Dual b D R) : D.has (perp b.flip R) := by
  obtain ⟨P,hp,rfl⟩ := witness hr
  rw [double hb hc (hd hp)]
  exact hp

def opposite (hd : InAmbient (ambient S) D) (hb : Perfect b) (hc : Perfect b.flip)
    [Module ℚ (Space S)] [Module ℚ (Space T)] (l : WithLinear D ℚ) : Old (Space T) where
  has := Dual b D
  full := fun {_} [_] => dual_full
  cap := fun {_} [_] => dual_inter l hd
  sub := dual_pull l
  drop := fun h => dual_drop hd hb hc (named hd hb h) h
  diag := by
    have e := dual_scalar l hb 1
    simpa only [ScalarTerms.graph,one_smul] using e

variable [Module ℚ (Space S)] [Module ℚ (Space T)] (l : WithLinear D ℚ)

theorem forward : Reflect b D (opposite hd hb hc l) := by
  intro I _ P hp
  exact dual b hp

theorem backward : Reflect b.flip (opposite hd hb hc l) D := by
  intro I _ P hp
  exact reverse hd hb hc hp

theorem inside : InAmbient (ambient T) (opposite hd hb hc l) := by
  intro I _ P hp
  exact named hd hb hp

theorem linear : WithLinear (opposite hd hb hc l) ℚ :=
  ⟨dual_scalar l hb,dual_add l hb⟩

theorem closed (cl : ScalarGenerated.Closed (ambient S) D) :
    ScalarGenerated.Closed (ambient T) (opposite hd hb hc l) := by
  intro I _ P hp close
  have h : D.has (perp b.flip P) := by
    apply cl (hc.named hp)
    intro ε hε
    obtain ⟨Q,hq,d⟩ := close ε hε
    exact ⟨_,backward hd hb hc l hq,(isometry hc hp (inside hd hb hc l hq)).trans_lt d⟩
  rw [← double hc hb hp]
  exact forward hd hb hc l h

#print axioms opposite
#print axioms forward
#print axioms backward
#print axioms inside
#print axioms linear
#print axioms closed

end Graviterra.ScalarIteration.Negative
end
