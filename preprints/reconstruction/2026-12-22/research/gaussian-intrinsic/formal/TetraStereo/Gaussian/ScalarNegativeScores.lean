import TetraStereo.Gaussian.ScalarNegativeFork

/-!
# Graviterra — two equations and one retained coordinate

On the first two copies the first output equals the second input
plus respectively one or two times the first input. The first output
is free on the last three copies. The second output is the readout.
The Gaussian shear realizes every readout, while the candidate realizes
only zero.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "W" => V Five u hu
local notation "S" => model Five u hu
local notation "B" => broadcast (I := Five) u hu
local notation "M" => mask (I := Five) u hu
local notation "X₀" => candidate u hu
local notation "U₀" => shear Five u hu

abbrev Slots := Bool ⊕ Bool
def source : Bool → Slots := Sum.inl
def target : Bool → Slots := Sum.inr
def out (_ : Unit) : Slots := .inr true

def experimentSet : Set (Slots → W) := {v |
  B 0 (v (target false)) = B 0 (v (source true)) + B 0 (v (source false)) ∧
  B 1 (v (target false)) = B 1 (v (source true)) +
    (B 1 (v (source false)) + B 1 (v (source false)))}

variable [Module ℚ (V Five u hu)]
local notation "P" => experimentSet u hu

theorem constraint (i : Five) (a : ℚ) (hi : i = 0 ∨ i = 1) :
    (tests u hu).completed.has {v : Slots → W | B i (v (target false)) =
      B i (v (source true)) + a • B i (v (source false))} := by
  let A (_ : Unit) : Slots → ℚ := Sum.elim (fun b => if b then 1 else a)
    (fun b => if b then 0 else -1)
  have h : (tests u hu).completed.has (gate u hu i) := (tests u hu).seen _ (hi.imp
    (fun e => congrArg (gate u hu) e) (fun e => congrArg (gate u hu) e))
  convert ScalarMatrixRules.preimage (tests u hu).linear A h using 1
  ext v
  change _ ↔ B i (ScalarMatrixRules.matrix A v ()) = 0
  rw [ScalarMatrixRules.matrix,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_bool]
  change B i (v (target false)) = B i (v (source true)) + a • B i (v (source false)) ↔
    B i ((1 : ℚ) • v (source true) + a • v (source false) +
      ((0 : ℚ) • v (target true) + (-1 : ℚ) • v (target false))) = 0
  have z : (0:ℚ) • v (target true) = 0 := by
    rw [← sub_self (1:ℚ),sub_smul,sub_self]
  have m : (-1:ℚ) • v (target false) = -v (target false) := neg_one_smul ℚ _
  rw [one_smul ℚ,z,zero_add,m,← sub_eq_add_neg,map_sub,map_add,map_rat_smul,
    sub_eq_zero,eq_comm]

theorem experiment_old : (tests u hu).completed.has P := by
  have a := constraint u hu 0 1 (.inl rfl)
  have b := constraint u hu 1 2 (.inr rfl)
  simp only [one_smul] at a
  simp only [two_smul ℚ] at b
  exact (tests u hu).completed.cap a b

theorem input : rank (select source '' P) ≤ 2 := by
  have a := (tests u hu).inside (experiment_old u hu)
  simpa only [Fintype.card_bool,Nat.cast_ofNat] using
    bound (ranks S) (image_has (select_has (ambient S).alg source) a)

theorem loss : score (ranked S) P source target out X₀ = 0 := by
  have h := (tests u hu).inside (experiment_old u hu)
  have m := image_has (select_has (ambient S).alg out)
    (part_has (graph_residual source target (candidate_graph u hu)) h)
  have e : response P source target out X₀ = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ((ambient S).zero m))
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨⟨a,b⟩,eq⟩ := hv
    have f := (res_zero _ _ _ _).mp eq
    rw [f false,first_value] at a
    rw [f false,second_value] at b
    have r : B 0 (v (source true)) = 0 := add_right_cancel (a.symm.trans (zero_add _).symm)
    have s : B 1 (v (source true)) = 0 := add_right_cancel (b.symm.trans (zero_add _).symm)
    exact funext fun _ => (f true).trans (placed u hu r s)
  rw [score,e]
  exact (ranks S).empty

omit [Module ℚ (V Five u hu)] in
theorem solve (a : ℤ) (w : W) : ∃ x, U₀ x - a • x = w := by
  obtain ⟨x,hx⟩ := (integral_bijective Five u hu
    (Polynomial.X - Polynomial.C a) (Polynomial.X_sub_C_ne_zero a)).2 w
  rw [map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at hx
  exact ⟨x,hx⟩

omit [Module ℚ (V Five u hu)] in
theorem assemble_two (a b : W) : ∃ v : W, B 0 v = B 0 a ∧ B 1 v = B 1 b := by
  let v := M {0} a + M {1} b
  have p : B 0 v = B 0 a := by
    unfold v
    rw [map_add,at_mask u hu a (Finset.mem_singleton_self 0),
      off_mask u hu b (show (0 : Five) ∉ ({1} : Finset Five) by decide),add_zero]
  have q : B 1 v = B 1 b := by
    unfold v
    rw [map_add,at_mask u hu b (Finset.mem_singleton_self 1),
      off_mask u hu a (show (1 : Five) ∉ ({0} : Finset Five) by decide),zero_add]
  exact ⟨v,p,q⟩

omit [Module ℚ (V Five u hu)] in
theorem reference_score : score (ranked S) P source target out U₀ = 1 := by
  have e : response P source target out U₀ = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨z,hz⟩ := (shear_bijective Five u hu).2 (y ())
    obtain ⟨a,ha⟩ := solve u hu 1 z
    obtain ⟨b,hb⟩ := solve u hu 2 z
    rw [one_smul,sub_eq_iff_eq_add] at ha
    have d : (2:ℤ) • b = b + b := two_smul ℤ b
    rw [d,sub_eq_iff_eq_add] at hb
    obtain ⟨v,p,q⟩ := assemble_two u hu a b
    have c (i : Five) (x : W) : B i (U₀ x) = U₀ (B i x) := (uniform_shear u hu _ _).symm
    let s := ScalarLift.pair v z
    refine ⟨Sum.elim s (U₀ ∘ s),⟨⟨?_,?_⟩,(res_zero _ _ _ _).mpr fun _ => rfl⟩,funext fun _ => hz⟩
    · change B 0 (U₀ v) = B 0 z + B 0 v
      rw [c,p,← c,ha,map_add]
    change B 1 (U₀ v) = B 1 z + (B 1 v + B 1 v)
    rw [c,q,← c,hb,map_add,map_add]
  rw [score,e,(ranks S).whole,Fintype.card_unit,Nat.cast_one]

#print axioms constraint
#print axioms experiment_old
#print axioms input
#print axioms loss
#print axioms solve
#print axioms assemble_two
#print axioms reference_score

end Graviterra.Gaussian.Cycle.Fork
end
