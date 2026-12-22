import TetraStereo.Gaussian.ScalarNegativePairing
import TetraStereo.Gaussian.ScalarReachLimit
import TetraStereo.Gaussian.ScalarArity
import TetraStereo.Gaussian.ScalarErrors

/-!
# Graviterra — rank-complement identity for projected scores

An arithmetic pairing is measured on all finite powers. The transpose
then has score equal to the codimension of the primal response, including
for experiments with repeated coordinates or hidden parameters.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S T : Hat.System} {G : Type} [AddCommGroup G]

structure Perfect (b : Space S →+ Space T →+ G) : Prop where
  named : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, Named P → Named (perp b P)
  balance : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, Named P →
    rank P + rank (perp b P) = (Fintype.card I : ℝ)

def Reflect (b : Space S →+ Space T →+ G) (D : Old (Space S)) (E : Old (Space T)) : Prop :=
  ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, D.has P → E.has (perp b P)

variable {b : Space S →+ Space T →+ G} {D : Old (Space S)} {E : Old (Space T)}
  {X : Space S →+ Space S} {Y : Space T →+ Space T}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  (i o : J → I) (k : K → I) {P : Set (I → Space S)}

theorem transpose_old [Module ℚ (Space S)] (l : WithLinear D ℚ) (r : Reflect b D E)
    (hp : D.has P) : E.has (transpose i o k b P) := r (ports_old i o k l hp)

theorem residual_pair (hp : (ambient S).alg.has P) (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    rank (pair (residual i o X) (select k) '' P) =
      rank (residual i o X '' P) + score (ranked S) P i o k X := by
  let R := pair (residual i o X) (select k) '' P
  have hR : (ambient S).alg.has R :=
    image_has (pair_has (graph_residual i o hx) (select_has (ambient S).alg k)) hp
  have e : rank R = rank (select Sum.inl '' R) + rank (part (select Sum.inl) R) :=
    nullity (ranks S) (select_has (ambient S).alg Sum.inl) hR
  have p := part_has (select_has (ambient S).alg Sum.inl) hR
  have z : rank (part (select Sum.inl) R) = rank (select Sum.inr '' part (select Sum.inl) R) := by
    apply select_rank (ranks S) p
    intro v hv h
    funext j
    cases j with
    | inl j => exact congrFun hv.2 j
    | inr j => exact congrFun h j
  have a : select Sum.inl '' R = residual i o X '' P := by unfold R; rw [image_image]; rfl
  have c : select Sum.inr '' part (select Sum.inl) R = response P i o k X := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨⟨v,hv,rfl⟩,eq⟩,rfl⟩
      exact ⟨v,⟨hv,eq⟩,rfl⟩
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,⟨⟨v,hv.1,rfl⟩,hv.2⟩,rfl⟩
  rw [a,z,c] at e
  exact e

theorem hidden_rank {Q : Set (Ports J K → Space T)}
    (hq : (ambient T).alg.has Q) (hy : (ambient T).alg.has (ScalarTerms.graph Y)) :
    rank (part (residual entry exit Y) (part (select sensor) Q)) =
    rank (select entry '' part (residual entry exit Y) (part (select sensor) Q)) :=
  select_rank (ranks T) (part_has (graph_residual entry exit hy)
    (part_has (select_has (ambient T).alg sensor) hq)) entry
    fun _ h e => unique h.2 e h.1.2

theorem visible_rank {Q : Set (Ports J K → Space T)}
    (hq : (ambient T).alg.has Q) (hy : (ambient T).alg.has (ScalarTerms.graph Y)) :
    rank (part (residual entry exit Y) Q) =
    rank (select visible '' part (residual entry exit Y) Q) :=
  select_rank (ranks T) (part_has (graph_residual entry exit hy) hq) visible
    fun _ h e => unique h.2 (funext fun j => congrFun e (.inl j))
      (funext fun k => congrFun e (.inr k))

theorem score_complement (hb : Perfect b) (h : Adjoint b X Y) (hp : (ambient S).alg.has P)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (hy : (ambient T).alg.has (ScalarTerms.graph Y))
    (hq : (ambient T).alg.has (transpose i o k b P)) :
    score (ranked S) P i o k X +
      score (ranked T) (transpose i o k b P) entry exit sensor Y = Fintype.card K := by
  let Q := transpose i o k b P
  have e : rank (part (residual entry exit Y) Q) = score (ranked T) Q entry exit sensor Y +
      rank (part (residual entry exit Y) (part (select sensor) Q)) := by
    have a : part (select sensor) (part (residual entry exit Y) Q) =
        part (residual entry exit Y) (part (select sensor) Q) := by ext; exact and_right_comm
    rw [← a]
    exact nullity (ranks T) (select_has (ambient T).alg sensor)
      (part_has (graph_residual entry exit hy) hq)
  unfold Q at e
  rw [visible_rank hq hy,projected_pair i o k h,hidden_rank hq hy,projected_hidden i o k h] at e
  have a := hb.balance (image_has (graph_residual i o hx) hp)
  have c := hb.balance (image_has (pair_has (graph_residual i o hx)
    (select_has (ambient S).alg k)) hp)
  rw [Fintype.card_sum,Nat.cast_add,residual_pair i o k hp hx] at c
  linarith only [e,a,c]

#print axioms transpose_old
#print axioms residual_pair
#print axioms hidden_rank
#print axioms visible_rank
#print axioms score_complement

end Graviterra.ScalarIteration.Negative
end
