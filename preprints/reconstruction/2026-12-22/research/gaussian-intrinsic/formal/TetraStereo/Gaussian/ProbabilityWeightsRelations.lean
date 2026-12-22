import TetraStereo.Gaussian.ProbabilityWeightsProjection

/-!
# Graviterra — affine distances to all old binary relations

Distance to a fixed old binary relation is a weighted mean of three
distances. Its distance to the shear bounds both of the other distances
from above. Each pair of the three graphs has distance two.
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
open Gaussian.Cycle (src dst equation_zero)
open ScalarIteration

section
variable {R : Hat.System}

def binary (P : Set (Bool → Space R)) (T : Space R →+ Space R) :=
  ScalarTable.dist (ranked R) P (ScalarTerms.graph T)

theorem binary_eq (P : Set (Bool → Space R)) {T : Space R →+ Space R}
    (h : (ambient R).alg.has (ScalarTerms.graph T)) :
    binary P T = rank P + 1 - 2 * score (ranked R) P src dst id T := by
  have e : part (residual src dst T) P = P ∩ ScalarTerms.graph T := by
    ext v
    exact ⟨fun z => ⟨z.1,((res_zero _ _ _ _).mp z.2 ()).symm⟩,
      fun z => ⟨z.1,(res_zero _ _ _ _).mpr fun _ => Eq.symm z.2⟩⟩
  rw [binary,ScalarTable.dist,graph_rank (ranks R) h,score_identity,e]
  rfl

theorem binary_pair {P : Set (Bool → Space R)} {F T : Space R →+ Space R}
    (hp : (ambient R).alg.has P)
    (hf : (ambient R).alg.has (ScalarTerms.graph F))
    (ht : (ambient R).alg.has (ScalarTerms.graph T))
    (apart : ∀ v, F v = T v → v = 0) : 2 ≤ binary P F + binary P T := by
  have a := ScalarTable.triangle (ranks R) hf hp ht
  rw [graph_distance hf ht,distance_coincide _ _ hf ht,← fixed_score,
    equation_zero apart,sub_zero,mul_one,dist_symm _ (ScalarTerms.graph F) P] at a
  exact a

end


variable [Module ℚ (Gaussian.V I u hu)] (s : Gaussian.Selection D)
  (x : Weighted D a b X) (y : Weighted D c d Y)
include s
variable {P : Set (Bool → W)} (hp : D.has P)
include hp

theorem binary_generic {F : AddMonoid.End W} (old : D.has (ScalarTerms.graph F))
    (k : Preserves D F) : binary P F ≤ binary P U₀ := by
  have h := (kernel_budget src dst s.ctx.inside s.linear s.closed s.admissible_shear
    (s.ctx.inside old) k (one s.ctx.inside (s.ctx.inside old)) hp).1
  rw [binary_eq P (s.ctx.inside old),binary_eq P s.admissible_shear.graph,
    score_identity,score_identity]
  linarith only [h]

theorem binary_bounds :
    (2 ≤ binary P 𝟙 + binary P 𝟚) ∧
    (2 ≤ binary P 𝟙 + binary P U₀) ∧
    (2 ≤ binary P 𝟚 + binary P U₀) ∧
    (binary P 𝟙 ≤ binary P U₀) ∧ (binary P 𝟚 ≤ binary P U₀) := by
  have i : D.has (ScalarTerms.graph 𝟙) := D.diag
  have t := Gaussian.Cycle.twice_old s.linear
  have z := s.admissible_shear.graph
  have h := s.ctx.inside hp
  exact ⟨binary_pair h (s.ctx.inside i) (s.ctx.inside t) separated,
    binary_pair h (s.ctx.inside i) z (selected_separation s i),
    binary_pair h (s.ctx.inside t) z (selected_separation s t),
    binary_generic s hp i (fun _ _ e => e),
    binary_generic s hp t (double_stable s.ctx.inside)⟩

include x

theorem Weighted.binary_eq :
    binary P X = a * binary P 𝟙 + b * binary P 𝟚 + (1-a-b) * binary P U₀ := by
  have i : (ambient S).alg.has (ScalarTerms.graph 𝟙) := (ambient S).alg.diag
  have t := s.ctx.inside (Gaussian.Cycle.twice_old s.linear)
  rw [ProbabilityMask.binary_eq P x.graph,ProbabilityMask.binary_eq P i,
    ProbabilityMask.binary_eq P t,ProbabilityMask.binary_eq P s.admissible_shear.graph,
    x hp src dst id]
  ring

theorem Weighted.binary_stability :
    (2*a-1)*binary P 𝟙 ≤ binary P X - 2*(1-a) ∧
    (2*b-1)*binary P 𝟚 ≤ binary P X - 2*(1-b) ∧
    (1-2*(max a b))*(binary P U₀-1) ≤ binary P X - 1 := by
  obtain ⟨l,m,n,f,g⟩ := binary_bounds s hp
  obtain ⟨p,q,r⟩ := x.triangle s
  rw [x.binary_eq s hp]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left l q, mul_le_mul_of_nonneg_left m r]
  · linarith only [mul_le_mul_of_nonneg_left l p, mul_le_mul_of_nonneg_left n r]
  have z : 0 ≤ max a b := le_max_of_le_left p
  linarith only [mul_le_mul_of_nonneg_left l z,
    mul_le_mul_of_nonneg_left f (sub_nonneg.mpr (le_max_left a b)),
    mul_le_mul_of_nonneg_left g (sub_nonneg.mpr (le_max_right a b))]

#print axioms binary_eq
#print axioms binary_pair
#print axioms binary_generic
#print axioms binary_bounds
#print axioms Weighted.binary_eq
#print axioms Weighted.binary_stability

end Graviterra.ProbabilityMask
