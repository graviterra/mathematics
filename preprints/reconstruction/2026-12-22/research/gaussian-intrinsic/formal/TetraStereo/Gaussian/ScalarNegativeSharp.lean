import TetraStereo.Gaussian.ScalarNegativeCase
import TetraStereo.Gaussian.ScalarMixMasks

/-!
# Graviterra — exact size of the failure on the five-copy diagram

The last three copies together provide a null history of rank three
fifths that attains the upper bound. Every pair of starting inputs is
allowed. Consequently the conjectured estimate misses by exactly one
fifth at price four.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "W" => V Five u hu
local notation "S" => model Five u hu
local notation "X" => candidate u hu
local notation "P" => experimentSet u hu

theorem input_eq : rank (select source '' P) = 2 := by
  have e : select source '' P = univ := by
    apply eq_univ_of_forall
    intro y
    let z := y true + X (y false)
    refine ⟨Sum.elim y (fun _ => z),⟨?_,?_⟩,rfl⟩
    · exact ((broadcast u hu 0).map_add (y true) (X (y false))).trans
        (congrArg (broadcast u hu 0 (y true) + ·) (first_value u hu _))
    exact ((broadcast u hu 1).map_add (y true) (X (y false))).trans
      (congrArg (broadcast u hu 1 (y true) + ·) (second_value u hu _))
  rw [e]
  have a : rank (univ : Set (Bool → W)) = (Fintype.card Bool : ℝ) := (ranks S).whole
  simpa using a

variable [Module ℚ (V Five u hu)]

theorem null_mass : 3/5 ≤ rank (gate u hu 0 ∩ gate u hu 1) := by
  let s : Finset Five := {2,3,4}
  let A := (univ : Set (Unit → W))
  have a : (ambient S).alg.has A := (ambient S).alg.full
  have b := (tests u hu).inside ((tests u hu).completed.cap
    ((tests u hu).seen (gate u hu 0) (.inl rfl)) ((tests u hu).seen (gate u hu 1) (.inr rfl)))
  have e : rank (piece A s) = 3/5 := by
    rw [masked_rank s a (fun _ _ _ => mem_univ _)]
    have f : rank A = (Fintype.card Unit : ℝ) := (ranks S).whole
    rw [f,fraction,show s.card = 3 by unfold s; decide]
    norm_num [Five]
  rw [← e]
  apply mono (ranks S) (image_has (act_has (mask_graph u hu s)) a) b
  rintro _ ⟨v,_,rfl⟩
  exact ⟨off_mask u hu _ (show (0 : Five) ∉ s by unfold s; decide),
    off_mask u hu _ (show (1 : Five) ∉ s by unfold s; decide)⟩

theorem exact_four : History.curve (tests u hu).completed X 4 = 9/5 := by
  refine le_antisymm (ceiling u hu) ?_
  let A := gate u hu 0 ∩ gate u hu 1
  let H := {v : Times → W | select ScalarIteration.first v ∈ A ∧ select next v = 0}
  have ha : (tests u hu).completed.has A :=
    (tests u hu).completed.cap ((tests u hu).seen _ (.inl rfl)) ((tests u hu).seen _ (.inr rfl))
  have h : (tests u hu).completed.has H :=
    (tests u hu).completed.cap ((tests u hu).completed.pull ScalarIteration.first ha)
      ((tests u hu).completed.pull next (bot_has _))
  have e : select ScalarIteration.first '' H = A := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr fun _ hv => hv.1
    intro v hv
    let w (t : Times) := if t.1 = 0 then v t.2 else 0
    refine ⟨w,⟨hv,funext fun j => ?_⟩,rfl⟩
    change (if j.1.succ = 0 then v j.2 else 0) = 0
    rw [if_neg (Fin.succ_ne_zero j.1)]
  have m : 3/5 ≤ rank H := by
    have z : rank H = rank (select ScalarIteration.first '' H) := by
      apply select_rank (ranks S) ((tests u hu).inside h) ScalarIteration.first
      intro v hv p
      funext ⟨t,j⟩
      induction t using Fin.cases with
      | zero => exact congrFun p j
      | succ i => exact congrFun hv.2 (i,j)
    rw [z,e]
    exact null_mass u hu
  have d : list X H = H := by
    refine Subset.antisymm (fun _ hv => hv.1) fun v hv => ⟨hv,(res_zero _ _ _ _).mpr ?_⟩
    have z (i : Fin 4) : X (v (i,())) = 0 := by
      induction i using Fin.cases with
      | zero => exact placed u hu hv.1.1 hv.1.2
      | succ i => exact (congrArg X (congrFun hv.2 (i,()))).trans (candidate u hu).map_zero
    rintro ⟨j,⟨⟩⟩
    exact (congrFun hv.2 (j,())).trans (z _).symm
  have t := History.test_le (tests u hu).inside (tests u hu).closed (candidate_graph u hu)
    (candidate_keeps u hu) (n := 2) (t := 1) ⟨zero_le_one,le_rfl⟩ h
  rw [profit,d,charge,blend] at t
  norm_num at t
  linarith only [t,m]

theorem margin :
    4 * (score (ranked S) P source target out (shear Five u hu) -
      score (ranked S) P source target out X) -
      (rank (select source '' P) + Fintype.card Unit * History.curve (tests u hu).completed X 4)
      = 1/5 := by
  rw [reference_score,loss,input_eq,exact_four]
  norm_num

#print axioms input_eq
#print axioms null_mass
#print axioms exact_four
#print axioms margin

end Graviterra.Gaussian.Cycle.Fork
end
