import TetraStereo.Gaussian.ScalarNegativeCost

/-!
# Graviterra — input charge and the intrinsic loss inequality

Transpose the presentation, subtract the free terminal pulses and
use the resulting history estimate to obtain a uniform allowance.
Conversely, testing an allowance at any arithmetic preserving operator
bounds its loss by the row curve. These bounds concern the exact
arithmetic response ranks.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain Signal Grid
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → Space S)} {F : Readout S K} {a q : ℝ}
  [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hu : Admissible D U)

local notation "B" => universal_perfect S
local notation "C" => universal_reverse S

include hd cl l hu

theorem input_allowance (hp : D.has P) (i o : J → I) (k : K → I) :
    rank (select i '' P) ∈ allowances D U (response P i o k) := by
  have he : InAmbient (ambient S) (opposite hd B C l) := inside hd B C l
  have ce : ScalarGenerated.Closed (ambient S) (opposite hd B C l) := closed hd B C l cl
  have le' := linear hd B C l
  have rev : Reflect (universal S).flip (opposite hd B C l) D := backward hd B C l
  obtain ⟨Z,hz,u⟩ := adjoint B hu.graph
  have hz' := admissible hd cl he ce le' hu hz B C rev u
  have hq := transpose_old i o k l (forward hd B C l) hp
  have hf : Presents D (response P i o k) := ⟨_,_,inferInstance,inferInstance,_,i,o,k,hp,rfl⟩
  have r := related i o k B (hd hp) (he hq)
  have m := image_has (select_has (ambient S).alg i) (hd hp)
  have f := (B).balance m
  refine allowance_of_bound hd he ce B C rev hf r hu.graph hz u ?_
  intro n
  have d := estimate he hq ((B).named m) (fun _ h => vertical i o k _ h) ce le' hz' n
  rw [← f,add_sub_cancel_right] at d
  exact (hull_trace entry exit sensor he ce hq n).trans d

variable (hf : Presents D F)
include hf

theorem available_cost : (allowances D U F).Nonempty := by
  obtain ⟨I,J,_,_,P,i,o,k,hp,rfl⟩ := hf
  exact ⟨_,input_allowance hd cl l hu hp i o k⟩

omit hu in
theorem test_allowance (hx : Named (ScalarTerms.graph X)) (keep : Preserves D X)
    (hq : 1 ≤ q) (ha : a ∈ allowances D U F) :
    q * (rank (F U) - rank (F X)) - Fintype.card K * rowCurve D X q ≤ a := by
  obtain ⟨n,t,ht,rfl⟩ := History.split_length hq
  obtain ⟨A,p,z,r⟩ := ha n t ht
  have d : revenue X t A ≤ Fintype.card K * rowCurve D X ((n:ℝ)+1+t) :=
    (row_optimum hd cl l hx keep n ht K).2 ⟨_,p,rfl⟩
  have m : rank (polynomial X (n+1) '' A) ≤ rank (F X) :=
    mono (ranks S) (image_has (polynomial_named hx (n+1)) (hd p)) (output_named hd hf hx)
      (z X hx keep)
  unfold revenue at d
  linarith only [r,d,mul_le_mul_of_nonneg_left m (zero_le_one.trans hq)]

theorem nonnegative_allowance (ha : a ∈ allowances D U F) : 0 ≤ a := by
  have e := (profile hd cl l hu.graph hu.keep).vanish _ (le_refl 1)
  simpa only [sub_self,mul_zero,e] using test_allowance hd cl l hf hu.graph hu.keep (le_refl 1) ha

theorem cost_nonnegative : 0 ≤ cost D U F :=
  le_csInf (available_cost hd cl l hu hf) (fun _ h => nonnegative_allowance hd cl l hu hf h)

theorem cost_le (ha : a ∈ allowances D U F) : cost D U F ≤ a :=
  csInf_le ⟨0,fun _ h => nonnegative_allowance hd cl l hu hf h⟩ ha

theorem intrinsic_decline (hx : Named (ScalarTerms.graph X)) (keep : Preserves D X) (hq : 1 ≤ q) :
    q * (rank (F U) - rank (F X)) ≤ cost D U F + Fintype.card K * rowCurve D X q :=
  sub_le_iff_le_add.mp (le_csInf (available_cost hd cl l hu hf)
    (fun _ h => test_allowance hd cl l hf hx keep hq h))

omit hf in
theorem input_cost (hp : D.has P) (i o : J → I) (k : K → I) :
    cost D U (response P i o k) ≤ rank (select i '' P) :=
  cost_le hd cl l hu ⟨_,_,inferInstance,inferInstance,_,i,o,k,hp,rfl⟩
    (input_allowance hd cl l hu hp i o k)

#print axioms input_allowance
#print axioms available_cost
#print axioms test_allowance
#print axioms nonnegative_allowance
#print axioms cost_nonnegative
#print axioms cost_le
#print axioms intrinsic_decline
#print axioms input_cost

end Graviterra.ScalarIteration.Negative
end
