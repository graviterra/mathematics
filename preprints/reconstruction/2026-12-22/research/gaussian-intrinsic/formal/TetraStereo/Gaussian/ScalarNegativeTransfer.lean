import TetraStereo.Gaussian.ScalarNegativeAdjoint
import TetraStereo.Gaussian.ScalarColumnExact

/-!
# Graviterra — avoidance is preserved under taking the adjoint

For the transpose of a relation with no readout, the vertical part
embeds into the annihilator of the input range. The original one-step
kernel inequality therefore implies the one-step inequality for the
adjoint, for every old dual relation. No genericity hypothesis on
the adjoint is needed.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {D : Old (Space S)} {E : Old (Space T)}
  {X : Space S →+ Space S} {Y : Space T →+ Space T}

theorem preserve (he : InAmbient (ambient T) E) (hb : Perfect b) (hc : Perfect b.flip)
    (r : Reflect b.flip E D) (h : Adjoint b X Y) (keep : Preserves D X) : Preserves E Y := by
  intro I _ P hp v hv
  rw [← double hc hb (he hp)]
  intro w hw
  have e := keep (r hp) w hw v hv
  change ∑ i, b (X (w i)) (v i) = 0 at e
  change ∑ i, b (w i) (Y (v i)) = 0
  exact (Finset.sum_congr rfl (fun _ _ => (h _ _).symm)).trans e

theorem vertical_bound {I J : Type} [Fintype I] [Fintype J]
    (i o : J → I) {P : Set (I → Space S)}
    (hp : (ambient S).alg.has P) (hb : Perfect b)
    (hQ : (ambient T).alg.has (transpose i o (Empty.elim : Empty → I) b P)) :
    rank (part (select entry) (transpose i o (Empty.elim : Empty → I) b P)) ≤
      rank (perp b (select i '' P)) := by
  let Q := transpose i o (Empty.elim : Empty → I) b P
  have u := part_has (select_has (ambient T).alg entry) hQ
  have e : rank (part (select entry) Q) = rank (select exit '' part (select entry) Q) := by
    apply select_rank (ranks T) u
    intro w hw h
    funext j
    rcases j with j|j|j
    · exact congrFun hw.2 j
    · exact congrFun h j
    exact j.elim
  rw [e]
  apply mono (ranks T) (image_has (select_has (ambient T).alg exit) u)
    (hb.named (image_has (select_has (ambient S).alg i) hp))
  rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩
  have f := hw.1 _ ⟨v,hv,rfl⟩
  have z (j : J) : w (.inl j) = 0 := congrFun hw.2 j
  simp only [Fintype.sum_sum_type,ports,assemble,Sum.elim_inl,Sum.elim_inr,z,
    _root_.map_zero,Pi.neg_apply,map_neg,AddMonoidHom.neg_apply,Finset.sum_const_zero,
    Finset.sum_neg_distrib,Finset.univ_eq_empty,Finset.sum_empty,zero_add,add_zero,neg_eq_zero] at f
  exact f

theorem transpose_vertical [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
    (l : WithLinear D ℚ) (he : InAmbient (ambient T) E)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (hy : (ambient T).alg.has (ScalarTerms.graph Y))
    (hb : Perfect b) (r : Reflect b D E) (h : Adjoint b X Y)
    (v : Vertical E Y) : Vertical D X := by
  intro I J _ _ P hp i o
  let k : Empty → I := Empty.elim
  let Q := transpose i o k b P
  have q : E.has Q := transpose_old i o k l r hp
  have u := v q entry exit
  have g := vertical_bound i o (hd hp) hb (he q)
  have a := graph_residual entry exit (J := J) (I := Ports J Empty) hy
  have f : rank (part (residual entry exit Y) (part (select sensor) Q)) ≤
      rank (part (residual entry exit Y) Q) :=
    mono (ranks T) (part_has a (part_has (select_has (ambient T).alg sensor) (he q)))
      (part_has a (he q)) (fun _ hw => ⟨hw.1.1,hw.2⟩)
  rw [hidden_rank (he q) hy,projected_hidden i o k h] at f
  have m := hb.balance (image_has (select_has (ambient S).alg i) (hd hp))
  have n := hb.balance (image_has (graph_residual i o hx) (hd hp))
  have x : rank P = rank (residual i o X '' P) + rank (part (residual i o X) P) :=
    nullity (ranks S) (graph_residual i o hx) (hd hp)
  have y : rank P = rank (select i '' P) + rank (part (select i) P) :=
    nullity (ranks S) (select_has (ambient S).alg i) (hd hp)
  linarith only [f.trans (u.trans g),m,n,x,y]

theorem admissible [Module ℚ (Space T)] (hd : InAmbient (ambient S) D)
    (cd : ScalarGenerated.Closed (ambient S) D) (he : InAmbient (ambient T) E)
    (ce : ScalarGenerated.Closed (ambient T) E) (l : WithLinear E ℚ)
    (hx : Admissible D X) (hy : (ambient T).alg.has (ScalarTerms.graph Y))
    (hb : Perfect b) (hc : Perfect b.flip) (r : Reflect b.flip E D) (h : Adjoint b X Y) :
    Admissible E Y := by
  have keep : Preserves E Y := preserve he hb hc r h hx.keep
  have e : Adjoint b.flip Y X := fun _ _ => (h _ _).symm
  exact ⟨hy,keep,(vertical_iff he ce l hy keep).mp
    (transpose_vertical he l hd hy hx.graph hc r e (ScalarIteration.vertical hd cd hx))⟩

#print axioms preserve
#print axioms vertical_bound
#print axioms transpose_vertical
#print axioms admissible

end Graviterra.ScalarIteration.Negative
end
