import TetraStereo.Gaussian.ProbabilityWeightsRelations
import TetraStereo.Gaussian.ProbabilityWeightsLaw
import TetraStereo.Gaussian.ScalarColumnDistance

/-!
# Graviterra — the half-weight threshold for arbitrary binary relations

The best old total operator and the best old binary relation solve
different minimization problems. Above one half the larger weight
forces a unique nearest relation. Below one half the entire set of
nearest relations agrees with the one for the shear.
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
open ScalarIteration

theorem binary_value {p q : ℝ} (h : 0 ≤ 1-p-q) :
    1 - (max ((1+1)*p-1) 0 + max ((1+1)*q-1) 0) =
      min 1 (2 * (1 - max p q)) := by
  simp only [min_def,max_def]
  split_ifs <;> linarith


variable [Module ℚ (Gaussian.V I u hu)] (s : Gaussian.Selection D)
  (x : Weighted D a b X) (y : Weighted D c d Y)
include s
include x

theorem Weighted.closest_binary :
    IsLeast {r : ℝ | ∃ P : Set (Bool → W), D.has P ∧ binary P X = r}
      (min 1 (2 * (1 - max a b))) := by
  have e := nearest s.ctx.inside s.closed s.linear x.graph (x.keep s)
  rw [DegreeLaw.mass_zero,representation,(x.mixture s).formula s.ctx.inside s.closed s.linear,
    Nat.cast_one,binary_value (x.triangle s).2.2] at e
  exact e

variable {P : Set (Bool → W)} (hp : D.has P)
include hp

theorem Weighted.first_majority (ha : 1 < 2*a) :
    binary P X = 2*(1-a) ↔ P = ScalarTerms.graph 𝟙 := by
  have h : (ambient S).alg.has (ScalarTerms.graph 𝟙) := (ambient S).alg.diag
  constructor
  · intro e
    apply dist_zero (ranks S) (s.ctx.inside hp) h
    by_contra! pos
    have p := mul_pos (sub_pos.mpr ha) pos
    have z := (x.binary_stability s hp).1
    rw [e,sub_self] at z
    exact p.not_ge z
  intro e
  rw [e,binary,graph_distance h x.graph,(x.ordinary s).1]

theorem Weighted.second_majority (hb : 1 < 2*b) :
    binary P X = 2*(1-b) ↔ P = ScalarTerms.graph 𝟚 := by
  have h := s.ctx.inside (Gaussian.Cycle.twice_old s.linear)
  constructor
  · intro e
    apply dist_zero (ranks S) (s.ctx.inside hp) h
    by_contra! pos
    have p := mul_pos (sub_pos.mpr hb) pos
    have z := (x.binary_stability s hp).2.1
    rw [e,sub_self] at z
    exact p.not_ge z
  intro e
  rw [e,binary,graph_distance h x.graph,(x.ordinary s).2]

theorem Weighted.no_majority (h : 2 * max a b < 1) :
    binary P X = 1 ↔ binary P U₀ = 1 := by
  obtain ⟨l,_,_,u,v⟩ := binary_bounds s hp
  constructor
  · intro e
    have t : 1 ≤ binary P U₀ := by linarith only [l,u,v]
    apply le_antisymm _ t
    by_contra! pos
    have p := mul_pos (sub_pos.mpr h) (sub_pos.mpr pos)
    have z := (x.binary_stability s hp).2.2
    rw [e,sub_self] at z
    exact p.not_ge z
  intro e
  have f : binary P 𝟙 = 1 := by linarith only [e,l,u,v]
  have g : binary P 𝟚 = 1 := by linarith only [e,l,u,v]
  rw [x.binary_eq s hp,e,f,g]
  ring

#print axioms binary_value
#print axioms Weighted.closest_binary
#print axioms Weighted.first_majority
#print axioms Weighted.second_majority
#print axioms Weighted.no_majority

end Graviterra.ProbabilityMask
