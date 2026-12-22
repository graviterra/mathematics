import TetraStereo.Gaussian.ScalarErrors
import TetraStereo.Gaussian.ScalarFullRank
import TetraStereo.Gaussian.HatTable

/-!
# Graviterra — recovering the graph from the scores

Retain every output coordinate. A single operator call on two free
variables then has the literal graph as its response. In this arithmetic
model Hat.rank assigns zero to a set which is not named. A graph score
of one therefore already supplies the arithmetic graph hypothesis.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat ScalarTable ScalarTerms

variable {S : Hat.System} {J K : Type}
  (P : Set (J → Space S)) (i o : K → J) (X : Space S →+ Space S)

theorem score_identity : score (ranked S) P i o id X = rank (part (residual i o X) P) := by
  change rank (id '' part (residual i o X) P) = _
  rw [Set.image_id]

local notation "src" => (fun _ : Unit => false)
local notation "dst" => (fun _ : Unit => true)

theorem score_graph :
    score (ranked S) univ src dst id X = rank (ScalarTerms.graph X) := by
  rw [score_identity]
  apply congrArg rank
  ext v
  exact ⟨fun h => ((res_zero _ _ _ _).mp h.2 ()).symm,
    fun h => ⟨mem_univ _, (res_zero _ _ _ _).mpr (fun _ => Eq.symm h)⟩⟩

theorem score_names (e : score (ranked S) univ src dst id X = 1) :
    (ambient S).alg.has (ScalarTerms.graph X) := by
  classical
  rw [score_graph] at e
  change Named (ScalarTerms.graph X)
  by_contra no
  unfold Hat.rank at e
  rw [dif_neg no] at e
  exact zero_ne_one e

theorem score_cost : rank (select src '' ScalarTerms.graph X) = 1 := by
  have e : select src '' ScalarTerms.graph X = univ := by
    apply eq_univ_of_forall
    intro v
    exact ⟨ScalarLift.pair (v ()) (X (v ())),rfl,rfl⟩
  rw [e]
  exact (ranks S).whole.trans (by simp)

def coincide (F X : Space S →+ Space S) := {v : Unit → Space S | F (v ()) = X (v ())}

theorem coincide_has {F X : Space S →+ Space S}
    (hf : (ambient S).alg.has (ScalarTerms.graph F))
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    (ambient S).alg.has (coincide F X) := by
  have e : coincide F X = select src '' (ScalarTerms.graph F ∩ ScalarTerms.graph X) := by
    ext v
    constructor
    · intro h
      exact ⟨ScalarLift.pair (v ()) (F (v ())), ⟨rfl, (show F (v ()) = X (v ()) from h).symm⟩,rfl⟩
    rintro ⟨w,⟨p,q⟩,rfl⟩
    exact p.trans q.symm
  rw [e]
  exact image_has (select_has _ _) ((ambient S).alg.cap hf hx)

#print axioms score_identity
#print axioms score_graph
#print axioms score_names
#print axioms score_cost
#print axioms coincide_has

end Graviterra.ProbabilityMask
