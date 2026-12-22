import TetraStereo.Gaussian.ProbabilityWeightsProbes
import TetraStereo.Gaussian.ProbabilityWeightsBounds
import TetraStereo.Gaussian.ProbabilityMaskMetric
import TetraStereo.Gaussian.ScalarColumnError

/-!
# Graviterra — exact distance of arbitrary weighted score profiles

The sharp constant per unit of input rank is the maximum change of
the two visible weights. Two unit tests attain it. The same constant
is also a lower bound on operator rank distance, even when there is
no chosen common partition.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear ScalarTable ScalarTerms
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} {a b c d : ℝ}
  {D : Old (Space (gaussian I u hu))} {X Y : AddMonoid.End (Space (gaussian I u hu))}

local notation "S" => gaussian I u hu
local notation "W" => Space S
local notation "𝟙" => AddMonoidHom.id W
local notation "𝟚" => Gaussian.Cycle.twice W
local notation "U₀" => shear I u hu
open Gaussian.Cycle (src dst)
open ScalarIteration

variable [Module ℚ (Gaussian.V I u hu)] (s : Gaussian.Selection D)
  (x : Weighted D a b X) (y : Weighted D c d Y)
include s

theorem selected_budget {J K L : Type} [Fintype J] [Fintype K] [Fintype L]
    {P : Set (J → W)} (hp : D.has P) (i o : K → J) (k : L → J) :
    |score (ranked S) P i o k 𝟙 - score (ranked S) P i o k U₀| +
    |score (ranked S) P i o k 𝟚 - score (ranked S) P i o k U₀| ≤ rank (select i '' P) := by
  classical
  have h₁ : Gaussian.action I u hu 1 = 𝟙 := by rw [map_one]; rfl
  have h₂ : Gaussian.action I u hu (1+1) = 𝟚 := by rw [map_add,h₁]; rfl
  have ne : (1 : Dyadic.Field2) ≠ 1+1 := by
    intro eq
    exact zero_ne_one (add_left_cancel ((add_zero _).trans eq))
  have h := s.experiment_sub.errors i o k hp ({1,1+1} : Finset Dyadic.Field2)
  have hm : (1 : Dyadic.Field2) ∉ ({1+1} : Finset Dyadic.Field2) :=
    fun m => ne (Finset.mem_singleton.mp m)
  rw [Finset.sum_insert hm,Finset.sum_singleton] at h
  simpa only [h₁,h₂,Cubic.orbit,pow_zero,pow_one] using h

omit s [Module ℚ (Gaussian.V I u hu)] in
lemma probe_cost (F : W →+ W) : rank (select src '' ScalarTerms.graph F) = 1 :=
  score_cost F

include x y

theorem Weighted.accuracy_iff {ε : ℝ} :
    Accuracy D X Y ε ↔ max |a-c| |b-d| ≤ ε := by
  constructor
  · intro e
    have one := e.2 (P := ScalarTerms.graph 𝟙) D.diag src dst src
    have two := e.2 (Gaussian.Cycle.twice_old s.linear) src dst src
    rw [x.first s,y.first s,probe_cost,mul_one] at one
    rw [x.second s,y.second s,probe_cost,mul_one] at two
    exact max_le one two
  intro h
  refine ⟨(abs_nonneg _).trans (max_le_iff.mp h).1,?_⟩
  intro J K L _ _ _ P hp i o k
  rw [x hp i o k,y hp i o k]
  exact blend_bound (selected_budget s hp i o k) h

theorem Weighted.lower : max |a-c| |b-d| ≤ distance X Y := by
  have one := per_call x.graph y.graph src dst src
    (show (ambient S).alg.has (ScalarTerms.graph 𝟙) from (ambient S).alg.diag)
  have two := per_call x.graph y.graph src dst src
    (s.ctx.inside (Gaussian.Cycle.twice_old s.linear))
  rw [x.first s,y.first s,Fintype.card_unit,Nat.cast_one,one_mul] at one
  rw [x.second s,y.second s,Fintype.card_unit,Nat.cast_one,one_mul] at two
  exact max_le one two

theorem Weighted.per_call_iff {ε : ℝ} :
    (∀ {J K L : Type} [Fintype J] [Fintype K] [Fintype L] {P : Set (J → W)}, D.has P →
      ∀ (i o : K → J) (k : L → J),
        |score (ranked S) P i o k X - score (ranked S) P i o k Y| ≤
          (Fintype.card K : ℝ) * ε) ↔ max |a-c| |b-d| ≤ ε := by
  constructor
  · intro e
    have one := e (P := ScalarTerms.graph 𝟙) D.diag src dst src
    have two := e (Gaussian.Cycle.twice_old s.linear) src dst src
    rw [x.first s,y.first s,Fintype.card_unit,Nat.cast_one,one_mul] at one
    rw [x.second s,y.second s,Fintype.card_unit,Nat.cast_one,one_mul] at two
    exact max_le one two
  intro h J K L _ _ _ P hp i o k
  have z := (x.accuracy_iff s y).mpr h
  apply (z.2 hp i o k).trans
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_right
    (bound (ranks S) (image_has (select_has _ i) (s.ctx.inside hp))) z.1

#print axioms selected_budget
#print axioms Weighted.accuracy_iff
#print axioms Weighted.lower
#print axioms Weighted.per_call_iff

end Graviterra.ProbabilityMask
