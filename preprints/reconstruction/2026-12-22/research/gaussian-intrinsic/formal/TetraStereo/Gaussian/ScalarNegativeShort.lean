import TetraStereo.Gaussian.ScalarNegativeLaw

/-!
# Graviterra — equality of the two directional profiles through price two

The change of variables (a,b) ↦ (b,−a) identifies the kernel of the
degree-one polynomial row with a one-step trajectory. Under this change,
the terminal discount exactly becomes the discount of the trajectory.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}

abbrev Short := Index 1 Unit

def turn (v : Short → Space S) (p : Short) := if p.1 = 0 then v (1,()) else - v (0,())

theorem two_entries {v w : Short → Space S} (a : v (0,()) = w (0,()))
    (b : v (1,()) = w (1,())) : v = w := by
  funext ⟨i,⟨⟩⟩
  induction i using Fin.cases with
  | zero => exact a
  | succ i =>
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    exact b

theorem turn_onto : Surjective (turn (S := S)) := by
  intro v
  exact ⟨-turn v,two_entries (by change - -v (0,()) = _; rw [neg_neg])
    (by change - -v (1,()) = _; rw [neg_neg])⟩

theorem turn_old [Module ℚ (Space S)] (l : WithLinear D ℚ) :
    D.has (plot (turn (S := S))) := by
  let i (b : Bool) : Short ⊕ Short := if b then .inr (0,()) else .inl (1,())
  let j (b : Bool) : Short ⊕ Short := if b then .inr (1,()) else .inl (0,())
  convert D.cap (D.pull i D.diag) (D.pull j (l.scalar (-1))) using 1
  ext v
  change v ∘ Sum.inr = turn (v ∘ Sum.inl) ↔
    v (.inl (1,())) = v (.inr (0,())) ∧ (-1:ℚ) • v (.inl (0,())) = v (.inr (1,()))
  rw [neg_one_smul]
  exact ⟨fun h => ⟨(congrFun h (0,())).symm,(congrFun h (1,())).symm⟩,
    fun h => two_entries h.1.symm h.2.symm⟩

variable [Module ℚ (Space S)] {A : Set (Short → Space S)}
  (hx : (ambient S).alg.has (ScalarTerms.graph X))

theorem turn_rank (ha : Named A) : rank (turn '' A) = rank A := by
  have e : part turn A = {0} := by
    ext v
    refine ⟨fun h => two_entries ?_ (congrFun h.2 (0,())),?_⟩
    · exact neg_eq_zero.mp (congrFun h.2 (1,()))
    rintro rfl
    exact ⟨(ambient S).zero ha,two_entries rfl neg_zero⟩
  have d : rank A = rank (turn '' A) + rank (part turn A) :=
    nullity (ranks S) (turn_old (Hat.linear S)) ha
  have z : rank ({0} : Set (Short → Space S)) = 0 := (ranks S).empty
  rw [e,z,add_zero] at d
  exact d.symm

omit [Module ℚ (Space S)] in
theorem turn_list :
    list X (turn '' A) = turn '' part (polynomial X 1) A := by
  have e (v : Short → Space S) :
      residual prev next X (turn v) = 0 ↔ polynomial X 1 v = 0 := by
    rw [res_zero]
    have r : polynomial X 1 v () = v (0,()) + X (v (1,())) := by
      change (∑ i : Fin 2, (asEnd X ^ i.val) (v (i,()))) = _
      rw [Fin.sum_univ_two]
      change (asEnd X ^ 0) _ +
        (asEnd X ^ 1) _ = _
      rw [pow_zero,pow_one]
      rfl
    constructor
    · intro h
      have z : -v (0,()) = X (v (1,())) := h (0,())
      exact funext fun _ => by rw [r,← z,add_neg_cancel]; rfl
    intro h ⟨i,j⟩
    have t : i = 0 := Subsingleton.elim _ _
    subst i
    have a : v (0,()) + X (v (1,())) = 0 := r.symm.trans (congrFun h ())
    exact (eq_neg_of_add_eq_zero_right a).symm
  apply Subset.antisymm
  · rintro _ ⟨⟨v,hv,rfl⟩,t⟩
    exact ⟨v,⟨hv,(e v).mp t⟩,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨⟨v,hv.1,rfl⟩,(e v).mpr hv.2⟩

include hx

theorem turn_profit (ha : Named A) (t : ℝ) :
    profit X t (turn '' A) = revenue X t A := by
  have h := polynomial_named (J := Unit) hx 1
  have e : rank A = rank (polynomial X 1 '' A) + rank (part (polynomial X 1) A) :=
    nullity (ranks S) h ha
  have r : rank (select prev '' (turn '' A)) = rank (select last '' A) := by
    apply Eq.trans (image_eq (ranks S) (select_has (ambient S).alg prev)
      (select_has (ambient S).alg first) (image_has (turn_old (Hat.linear S)) ha)
      (by
        intro v _
        exact ⟨fun y => funext fun _ => congrFun y (0,()),fun y => funext fun p => by
          have a : p.1 = 0 := Subsingleton.elim _ _
          exact (congrArg (fun i : Fin 1 => v (i.castSucc,p.2)) a).trans (congrFun y ())⟩))
    rw [image_image]
    rfl
  rw [profit,turn_list,turn_rank (part_has h ha),charge,turn_rank ha,r,revenue,blend,
    Nat.cast_zero,eq_sub_of_add_eq' e.symm]
  ring

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (keep : Preserves D X)
include hd cl l keep

theorem short {q : ℝ} (hq : q ≤ 2) : rowCurve D X q = History.curve D X q := by
  rcases le_total q 1 with h|h
  · rw [(profile hd cl l hx keep).vanish _ h,History.vanish hd cl keep _ h]
  have ht : q-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith only [h],by linarith only [hq]⟩
  have e : q = ((0:ℕ):ℝ)+1+(q-1) := by norm_num
  rw [e]
  apply le_antisymm
  · apply (row_upper hd cl l hx keep ht).mpr
    intro A ha
    rw [← turn_profit hx (hd ha)]
    exact History.test_le hd cl hx keep ht (ScalarMatrixRules.map_image (turn_old l) ha)
  apply (History.upper_iff hd cl hx keep ht).mpr
  intro A ha
  have m := ScalarMatrixRules.map_preimage (turn_old l) ha
  have v := (row_upper hd cl l hx keep ht).mp le_rfl _ m
  rwa [← turn_profit hx (hd m),(turn_onto (S := S)).image_preimage] at v

#print axioms turn_onto
#print axioms turn_old
#print axioms turn_rank
#print axioms turn_list
#print axioms turn_profit
#print axioms short

end Graviterra.ScalarIteration.Negative
end
