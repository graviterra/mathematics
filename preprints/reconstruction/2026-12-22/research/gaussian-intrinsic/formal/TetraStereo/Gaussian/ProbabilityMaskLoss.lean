import TetraStereo.Gaussian.ScalarColumnScores

/-!
# Graviterra — the score variation costs only the difference on tested inputs

The estimate holds for any two arithmetic actions and every arithmetic
premise. Neither action needs to preserve that premise.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat ScalarTable ScalarTerms ScalarChain
variable {S : Hat.System} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → Space S)} {X Y : Space S →+ Space S}

theorem loss {Q : Set (I → Space S)} (k : K → I) (hp : (ambient S).alg.has P)
    (hq : (ambient S).alg.has Q) (s : Q ⊆ P) :
    rank (select k '' P) - rank (select k '' Q) ≤ rank P - rank Q := by
  have b := select_has (ambient S).alg k
  have a : rank P = rank (select k '' P) + rank (part (select k) P) :=
    nullity (ranks S) b hp
  have c : rank Q = rank (select k '' Q) + rank (part (select k) Q) :=
    nullity (ranks S) b hq
  have d : rank (part (select k) Q) ≤ rank (part (select k) P) :=
    mono (ranks S) (part_has b hq) (part_has b hp) fun _ h => ⟨s h.1,h.2⟩
  linarith only [a,c,d]

theorem difference_graph (J : Type) [Fintype J] (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) :
    (ambient S).alg.has (plot (act (X-Y) J)) :=
  minus_has (ranks S) (act_has hx) (act_has hy)

variable (i o : J → I) (k : K → I)
  (hp : (ambient S).alg.has P) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (hy : (ambient S).alg.has (ScalarTerms.graph Y))

include hp hx hy

theorem charged :
    score (ranked S) P i o k X - score (ranked S) P i o k Y ≤
      rank (act (X-Y) J '' (select i '' P)) := by
  let A := part (residual i o X) P
  let B := part (residual i o Y) P
  let C := part (residual i o Y) A
  have a := part_has (graph_residual i o hx) hp
  have b := part_has (graph_residual i o hy) hp
  have c := part_has (graph_residual i o hy) a
  have u : rank (select k '' C) ≤ rank (select k '' B) :=
    mono (ranks S) (image_has (select_has _ k) c) (image_has (select_has _ k) b)
      (image_mono (fun _ h => ⟨h.1.1,h.2⟩))
  have v : rank A = rank (residual i o Y '' A) + rank C :=
    nullity (ranks S) (graph_residual i o hy) a
  have w : rank (residual i o Y '' A) ≤ rank (act (X-Y) J '' (select i '' P)) := by
    apply mono (ranks S) (image_has (graph_residual i o hy) a)
      (image_has (difference_graph J hx hy) (image_has (select_has _ i) hp))
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨_,⟨t,ht.1,rfl⟩,?_⟩
    funext j
    rw [res_apply,(res_zero i o X t).mp ht.2 j]
    rfl
  have l : rank (select k '' A) - rank (select k '' C) ≤ rank A - rank C :=
    loss k a c (fun _ h => h.1)
  change rank (select k '' A) - rank (select k '' B) ≤ _
  linarith only [u,v,w,l]

theorem difference :
    |score (ranked S) P i o k X - score (ranked S) P i o k Y| ≤
      rank (act (X-Y) J '' (select i '' P)) := by
  refine abs_sub_le_iff.mpr ⟨charged i o k hp hx hy,?_⟩
  apply le_trans (charged i o k hp hy hx)
  apply le_of_eq
  apply image_eq (ranks S) (difference_graph J hy hx) (difference_graph J hx hy)
    (image_has (select_has _ i) hp)
  intro v _
  change act Y J v - act X J v = 0 ↔ act X J v - act Y J v = 0
  rw [sub_eq_zero,sub_eq_zero,eq_comm]

theorem per_input :
    |score (ranked S) P i o k X - score (ranked S) P i o k Y| ≤ rank (select i '' P) := by
  apply (difference i o k hp hx hy).trans
  have a := difference_graph J hx hy
  have b := image_has (select_has _ i) hp
  exact (le_add_of_nonneg_right (nonneg (ranks S) (part_has a b))).trans_eq
    (nullity (ranks S) a b).symm

#print axioms loss
#print axioms difference_graph
#print axioms charged
#print axioms difference
#print axioms per_input

end Graviterra.ProbabilityMask
end
