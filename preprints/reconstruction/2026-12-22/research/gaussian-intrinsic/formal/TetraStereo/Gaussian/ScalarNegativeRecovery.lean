import TetraStereo.Gaussian.ScalarNegativeReadout
import TetraStereo.Gaussian.ScalarSignalRecovery

/-!
# Graviterra — exact recovery of the loss curve

The optimal loss after intrinsic cost is exactly the row transform at
every real length and every readout width. An optimizer is obtained by
transposing a maximizing consecutive observation of the adjoint.
The objective and its feasible family are defined entirely on the
original space.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain Grid
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {K : Type} [Fintype K] {F : Signal.Readout S K} {q : ℝ}
  [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

local notation "B" => universal_perfect S
local notation "C" => universal_reverse S

def net (D : Old (Space S)) (U X : Space S →+ Space S) (F : Signal.Readout S K) (q : ℝ) :=
  q * (rank (F U) - rank (F X)) - cost D U F

include hd cl l hu hx keep

theorem net_le (hf : Signal.Presents D F) (hq : 1 ≤ q) :
    net D U X F q ≤ Fintype.card K * rowCurve D X q := by
  rw [net,sub_le_iff_le_add,add_comm (_ * _)]
  exact intrinsic_decline hd cl l hu hf hx keep hq

theorem recovery (hq : 1 ≤ q) (K : Type) [Fintype K] :
    IsGreatest {v : ℝ | ∃ F : Signal.Readout S K, Signal.Presents D F ∧ net D U X F q = v}
      (Fintype.card K * rowCurve D X q) := by
  constructor
  · have he : InAmbient (ambient S) (opposite hd B C l) := inside hd B C l
    have ce : ScalarGenerated.Closed (ambient S) (opposite hd B C l) := closed hd B C l cl
    have le' := linear hd B C l
    have rev : Reflect (universal S).flip (opposite hd B C l) D := backward hd B C l
    obtain ⟨Z,hz,u⟩ := adjoint B hu.graph
    have hz' := admissible hd cl he ce le' hu hz B C rev u
    obtain ⟨Y,hy,h⟩ := adjoint B hx
    have ky : Preserves (opposite hd B C l) Y := preserve he B C rev h keep
    obtain ⟨⟨H,hH,e⟩,_⟩ := Signal.recovery he ce le' hz' hy ky hq K
    obtain ⟨F,hf,r'⟩ := counterpart he le' hd C rev hH
    have r : Related (universal S) F H := r'.flip he C B hH
    have c := cost_le hd cl l hu hf (dual_allowance hd he ce B C rev hf r hu.graph hz u le' hz' hH)
    have a := r.ranks hd B hf hu.graph hz u
    have d := r.ranks hd B hf hx hy h
    refine ⟨F,hf,le_antisymm (net_le hd cl l hu hx keep hf hq) ?_⟩
    rw [row_eq_opposite hd cl l hx keep B C hy h,← e,Signal.net,net,
      eq_sub_of_add_eq' a,eq_sub_of_add_eq' d]
    linarith only [c]
  rintro _ ⟨F,hf,rfl⟩
  exact net_le hd cl l hu hx keep hf hq

theorem unary (hq : 1 ≤ q) :
    IsGreatest {v : ℝ | ∃ F : Signal.Readout S Unit, Signal.Presents D F ∧ net D U X F q = v}
      (rowCurve D X q) := by
  simpa using recovery hd cl l hu hx keep hq Unit

#print axioms net_le
#print axioms recovery
#print axioms unary

end Graviterra.ScalarIteration.Negative
end
