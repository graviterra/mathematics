import TetraStereo.Combinatorics.FairBridgeSharp
import TetraStereo.Combinatorics.FairBridgeOrbit

/-! # A scale-free fourth-root modulus on every positive bit pair

Squared distance is bounded by 1024 times the square root of twice
the mismatch rate. Either orientation of either answer works.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit Filter Topology
open scoped Classical
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S

theorem diameter (l m : Label) : dist h l m ^ 2 ≤ 4 := by
  have e (q : Label) : sq (G) (primitiveFlag h q) (origin (G)) = 1 := by
    simpa using AlphabetPlacement.gaussianEnergy (G) (primitiveFlag h q) (normal_primitive h q)
  rw [dist,Real.sq_sqrt (cost_nonneg _ _ _)]
  apply (via _ _ (origin (G))).trans
  rw [e,e]
  norm_num

theorem select_scale {r : ℝ} (pos : 0 < r) (small : r ≤ 1/8) :
    ∃ k : ℕ, 0 < k ∧ r ≤ 2/16^k ∧ 2/16^(k+1) < r := by
  have ex : ∃ n : ℕ, 2/16^n < r := by
    obtain ⟨n,y⟩ := (rate_limit.eventually
      (gt_mem_nhds (show (0:ℝ) < r/2 by positivity))).exists
    change 1/16^n < r/2 at y
    exact ⟨n,by rw [show (2:ℝ)/16^n = 2*(1/16^n) by ring]; linarith only [y]⟩
  have t := Nat.find_spec ex
  have k : 1 < Nat.find ex := by
    by_contra! z
    have e : Nat.find ex = 0 ∨ Nat.find ex = 1 := by omega
    rcases e with e|e <;> rw [e] at t <;> norm_num at t <;> linarith
  refine ⟨Nat.find ex - 1,by omega,le_of_not_gt (Nat.find_min ex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]

theorem holder_fourth (sel : SharpSelectorCost h)
    {s : Finset ℕ} {f g : Cube s → Bool} {l m : Label} (a : Reads l f) (b : Reads m g) :
    dist h l m ^ 4 ≤ 2097152 * rate f g := by
  by_cases eq : l = m
  · subst l
    rw [dist,sq_same,Real.sqrt_zero,zero_pow (by decide : 4 ≠ 0)]
    unfold rate
    positivity
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  by_cases small : rate f g ≤ 1/8
  · obtain ⟨k,hk,v,r⟩ := select_scale (diff_pos a b eq) small
    refine (pow_le_pow_left₀ (sq_nonneg _) (sharp_bound h sel hk a b v) 2).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r.le (by norm_num : (0:ℝ) ≤ 2097152))
    rw [div_pow,← pow_mul,show 2*k*2 = 4*k by omega,pow_mul,
      show (2:ℝ)^4 = 16 by norm_num, pow_succ]
    exact le_of_eq (by ring)
  refine (pow_le_pow_left₀ (sq_nonneg _) (diameter h l m) 2).trans ?_
  linarith only [small]

theorem holder (sel : SharpSelectorCost h)
    {s : Finset ℕ} {f g : Cube s → Bool} {l m : Label} (a : Reads l f) (b : Reads m g) :
    dist h l m ^ 2 ≤ 1024 * Real.sqrt (2 * rate f g) := by
  have w : 0 ≤ rate f g := by unfold rate;positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
  exact (holder_fourth h sel a b).trans (le_of_eq (by ring))

variable {X : Type} [Fintype X] (u : X ↪ ℕ)
theorem wire_holder (h : Output S) (sel : SharpSelectorCost h)
    (p q : Equiv.Perm (Bits X)) (i j : X) :
    sq (G) (wire h (lifted u p) (u i) true) (wire h (lifted u q) (u j) true) ≤
      1024 * Real.sqrt (2 * rate (answer p i) (answer q j)) := by
  have r := holder h sel (wire_reads u p i) (wire_reads u q j)
  rw [dist,Real.sq_sqrt (cost_nonneg _ _ _),rate_pull] at r
  exact r

#print axioms diameter
#print axioms select_scale
#print axioms holder_fourth
#print axioms holder
#print axioms wire_holder
end
end Graviterra.FairBridge
