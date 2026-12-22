import TetraStereo.Gaussian.ProbabilityMaskLoss
import TetraStereo.Gaussian.CentralPartitionAgreement

/-!
# Graviterra — rank distance controls individual observations

The price per operator call is at most the normalized rank distance of
the two operators. For an old comparison graph just one call recovers
that distance exactly.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat ScalarTable ScalarTerms ScalarWitness
variable {S : Hat.System} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → Space S)} {X Y : Space S →+ Space S}

def distance (X Y : Space S →+ Space S) : ℝ := weight (range (X-Y))

omit [Fintype J] in
theorem all_outputs (X : Space S →+ Space S) (J : Type) :
    act X J '' univ = box (fun _ : J => range X) := by
  apply Subset.antisymm
  · rintro _ ⟨v,_,rfl⟩
    exact fun j => ⟨v j,rfl⟩
  intro v hv
  choose z hz using show ∀ j, ∃ x, X x = v j from hv
  exact ⟨z,mem_univ _,funext hz⟩

variable (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (hy : (ambient S).alg.has (ScalarTerms.graph Y))
include hx hy

theorem image_single : Single (range (X-Y)) := by
  have h : Named (act (X-Y) Unit '' univ) :=
    image_has (difference_graph Unit hx hy) (ambient S).alg.full
  obtain ⟨P,e⟩ := h
  refine ⟨P,?_⟩
  rw [all_outputs] at e
  ext t
  rw [un,e]
  exact ⟨fun a => a (),fun a _ => a⟩

theorem price (J : Type) [Fintype J] :
    rank (act (X-Y) J '' univ) = Fintype.card J * distance X Y := by
  rw [all_outputs,product_rank _ (fun _ => image_single hx hy),distance]
  simp

theorem per_call (i o : J → I) (k : K → I) (hp : (ambient S).alg.has P) :
    |score (ranked S) P i o k X - score (ranked S) P i o k Y| ≤
      Fintype.card J * distance X Y := by
  rw [← price hx hy]
  apply (difference i o k hp hx hy).trans
  exact mono (ranks S)
    (image_has (difference_graph J hx hy) (image_has (select_has _ i) hp))
    (image_has (difference_graph J hx hy) (ambient S).alg.full) (image_mono (subset_univ _))

theorem equalizer : distance X Y = 1 - weight {x | X x = Y x} := by
  have n : rank (univ : Set (Unit → Space S)) = rank (act (X-Y) Unit '' univ) +
      rank (part (act (X-Y) Unit) univ) :=
    nullity (ranks S) (difference_graph Unit hx hy) (ambient S).alg.full
  have s : part (act (X-Y) Unit) univ = {v | X (v ()) = Y (v ())} := by
    ext v
    exact ⟨fun h => sub_eq_zero.mp (congrFun h.2 ()),
      fun h => ⟨mem_univ _,funext fun _ => sub_eq_zero.mpr h⟩⟩
  have h : rank (univ : Set (Unit → Space S)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [s,h,price hx hy,Fintype.card_unit,Nat.cast_one,one_mul] at n
  exact eq_sub_of_add_eq n.symm

theorem symmetric_distance : distance X Y = distance Y X := by
  rw [equalizer hx hy,equalizer hy hx,show {x | X x = Y x} = {x | Y x = X x} from
    Set.ext fun _ => eq_comm]

theorem graph_distance : ScalarTable.dist (ranked S) (ScalarTerms.graph X) (ScalarTerms.graph Y) =
    2 * distance X Y := by
  rw [CentralPartition.graph_distance (ranks S) hx hy,equalizer hx hy]
  rfl

#print axioms all_outputs
#print axioms image_single
#print axioms price
#print axioms per_call
#print axioms equalizer
#print axioms symmetric_distance
#print axioms graph_distance

end Graviterra.ProbabilityMask
end
