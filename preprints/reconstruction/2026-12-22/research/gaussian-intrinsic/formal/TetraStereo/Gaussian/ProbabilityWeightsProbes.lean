import TetraStereo.Gaussian.ProbabilityWeightsGraph
import TetraStereo.Gaussian.ProbabilityWeightsEigens
import TetraStereo.Gaussian.ScalarCopiesDetect
import TetraStereo.Gaussian.ScalarLocalSelected
import TetraStereo.Gaussian.ProbabilityMaskVisible

/-!
# Graviterra — two old unit probes determine the weights

One test imposes equality with the identity and one with doubling.
The shear contributes zero to both. The two eigenspaces have trivial
intersection, so their ranks also imply the weight triangle.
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
open Gaussian.Cycle (src dst equation_equal equation_zero equations)

variable [Module ℚ (Gaussian.V I u hu)] (s : Gaussian.Selection D)
  (x : Weighted D a b X) (y : Weighted D c d Y)
include s

theorem selected_separation {F : W →+ W} (old : D.has (ScalarTerms.graph F))
    (v : W) (e : F v = U₀ v) : v = 0 := by
  apply (Gaussian.observed_gap u hu (s.sub old)).invertible.1
  change F v - U₀ v = F 0 - U₀ 0
  rw [e,F.map_zero,(U₀).map_zero,sub_self,sub_self]

include x

theorem Weighted.first :
    score (ranked S) (ScalarTerms.graph 𝟙) src dst src X = a := by
  have old : D.has (ScalarTerms.graph 𝟙) := D.diag
  have e := x old src dst src
  rw [equation_equal,equation_zero separated,equation_zero (selected_separation s old)] at e
  simpa using e

theorem Weighted.second :
    score (ranked S) (ScalarTerms.graph 𝟚) src dst src X = b := by
  have old := Gaussian.Cycle.twice_old s.linear
  have e := x old src dst src
  have apart (v : W) (h : (𝟚) v = (𝟙) v) : v = 0 := separated v h.symm
  rw [equation_zero apart,equation_equal,equation_zero (selected_separation s old)] at e
  simpa using e

theorem Weighted.eigenranks : rank (coincide 𝟙 X) = a ∧ rank (coincide 𝟚 X) = b := by
  have p := x.first s
  have q := x.second s
  rw [score,equations] at p q
  exact ⟨p,q⟩

theorem Weighted.parts :
    (ambient S).alg.has (coincide 𝟙 X) ∧ (ambient S).alg.has (coincide 𝟚 X) :=
  ⟨coincide_has (ambient S).alg.diag x.graph,
    coincide_has (s.ctx.inside (Gaussian.Cycle.twice_old s.linear)) x.graph⟩

theorem Weighted.triangle : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 1-a-b := by
  obtain ⟨p,q⟩ := x.parts s
  obtain ⟨r,t⟩ := x.eigenranks s
  have h : rank (plus (coincide 𝟙 X) (coincide 𝟚 X)) ≤ (Fintype.card Unit : ℝ) :=
    bound (ranks S) (plus_has (ranks S) p q)
  rw [eigen_sum p q,r,t,Fintype.card_unit,Nat.cast_one] at h
  exact ⟨(nonneg (ranks S) p).trans_eq r,(nonneg (ranks S) q).trans_eq t,
    by linarith only [h]⟩

include y

theorem Weighted.score_iff : Agrees (ranked S) D X Y ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have l := h (P := ScalarTerms.graph 𝟙) D.diag src dst src
    have r := h (Gaussian.Cycle.twice_old s.linear) src dst src
    rw [x.first s,y.first s] at l
    rw [x.second s,y.second s] at r
    exact ⟨l,r⟩
  rintro ⟨rfl,rfl⟩
  exact x.agrees y

#print axioms selected_separation
#print axioms Weighted.first
#print axioms Weighted.second
#print axioms Weighted.eigenranks
#print axioms Weighted.parts
#print axioms Weighted.triangle
#print axioms Weighted.score_iff

end Graviterra.ProbabilityMask
