import TetraStereo.Gaussian.ScalarNegativeEnvelope
import TetraStereo.Gaussian.ScalarSignalCost

/-!
# Graviterra — duality on entire readout functions

A single transposed presentation computes the annihilator of every
response, simultaneously for every arithmetic operator. This is equality
of the actual output sets. Every presented readout on either side has
a counterpart on the other.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain Signal
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {D : Old (Space S)} {E : Old (Space T)}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {X : Space S →+ Space S} {Y : Space T →+ Space T}
  {P : Set (I → Space S)} {F : Readout S K} {H : Readout T K}

def Related (b : Space S →+ Space T →+ G) (F : Readout S K) (H : Readout T K) : Prop :=
  ∀ (X : Space S →+ Space S) (Y : Space T →+ Space T), Named (ScalarTerms.graph X) → Named (ScalarTerms.graph Y) →
    Adjoint b X Y → H Y = perp b (F X)

theorem output_named (hd : InAmbient (ambient S) D) (hf : Presents D F)
    (hx : Named (ScalarTerms.graph X)) : Named (F X) := by
  obtain ⟨I,J,_,_,P,i,o,k,hp,rfl⟩ := hf
  exact image_has (select_has (ambient S).alg k) (part_has (graph_residual i o hx) (hd hp))

theorem Related.flip (hd : InAmbient (ambient S) D) (hb : Perfect b) (hc : Perfect b.flip)
    (hf : Presents D F) (r : Related b F H) : Related b.flip H F := by
  intro Y X hy hx h
  rw [r _ _ hx hy (fun _ _ => (h _ _).symm),double hb hc (output_named hd hf hx)]

theorem Related.ranks (hd : InAmbient (ambient S) D) (hb : Perfect b)
    (hf : Presents D F) (r : Related b F H)
    (hx : Named (ScalarTerms.graph X)) (hy : Named (ScalarTerms.graph Y)) (h : Adjoint b X Y) :
    rank (F X) + rank (H Y) = Fintype.card K := by
  rw [r _ _ hx hy h]
  exact hb.balance (output_named hd hf hx)

theorem related (i o : J → I) (k : K → I) (hb : Perfect b) (hp : Named P)
    (hq : Named (transpose i o k b P)) :
    Related b (response P i o k) (response (transpose i o k b P) entry exit sensor) := by
  intro X Y hx hy h
  have a := image_has (select_has (ambient S).alg k) (part_has (graph_residual i o hx) hp)
  have c := image_has (select_has (ambient T).alg sensor)
    (part_has (graph_residual entry exit hy) hq)
  apply same c (hb.named a)
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩
    have e := hw.1 _ ⟨v,hv.1,rfl⟩
    rw [evaluate i o k h v w hw.2,Fintype.sum_sum_type] at e
    change (∑ j, b (residual i o X v j) (select entry w j)) +
      (∑ j, b (select k v j) (select sensor w j)) = 0 at e
    simp only [hv.2,Pi.zero_apply,_root_.map_zero,AddMonoidHom.zero_apply,
      Finset.sum_const_zero,zero_add] at e
    exact e
  exact add_left_cancel ((score_complement i o k hb h hp hx hy hq).trans (hb.balance a).symm)

theorem counterpart [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
    (l : WithLinear D ℚ) (he : InAmbient (ambient T) E)
    (hb : Perfect b) (r : Reflect b D E) (hf : Presents D F) :
    ∃ H : Readout T K, Presents E H ∧ Related b F H := by
  obtain ⟨I,J,_,_,P,i,o,k,hp,rfl⟩ := hf
  have hq := transpose_old i o k l r hp
  exact ⟨_,⟨_,_,inferInstance,inferInstance,_,entry,exit,sensor,hq,rfl⟩,
    related i o k hb (hd hp) (he hq)⟩

#print axioms output_named
#print axioms Related.flip
#print axioms Related.ranks
#print axioms related
#print axioms counterpart

end Graviterra.ScalarIteration.Negative
end
