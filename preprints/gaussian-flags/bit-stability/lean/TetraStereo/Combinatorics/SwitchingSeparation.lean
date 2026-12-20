import TetraStereo.Combinatorics.SwitchingTotal
import TetraStereo.Combinatorics.SwitchingFold

/-! # Separation of the two refinements by a single selector -/
namespace Graviterra.Switching
open GridMetric RankForcing RankForcing.Table SignedSelection Replication BorrowedBit
noncomputable section
variable {ι : Type} [DecidableEq ι] {n : ℕ}
  {S : Rules} (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S
local notation "J" => Bits (Fin n)
local notation "α" => Equiv.Perm (Bits ι)
open scoped Classical
namespace Deck
variable (d : Deck ι n)
open CubePaths Fintype
variable [Fintype ι]

theorem separation {j : J} (e : j ≠ blank) :
    2 - 2/(2:ℝ)^n ≤ sq (G) (panel h u 1 (d.arm blank)) (panel h u (d.turn j) (d.arm blank)) := by
  have m := total_cost h u (indicator (d.arm blank)) (fun a => indicator (d.arm a)) d.select
    (d.fix_total h u)
  change ∑ a, sq (G) (panel h u 1 (d.arm blank)) (panel h u 1 (d.arm a)) ≤
    ∑ a : J, sq (G) (panel h u d.select (d.arm blank)) (panel h u 1 (d.arm a)) at m
  simp_rw [arm_cost,constant_cost] at m
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const] at m
  have c : card (J) = 2^n := by simp [Bits]
  simp [c] at m
  rw [d.fold_cost h u e]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
  linarith only [m]

def middle (j : J) := (2:ℝ)⁻¹ • (indicator d.base + indicator (d.both j))

lemma middle_cost {j : J} (e : j ≠ blank) :
    sq (G) (schedule h u 1 (d.middle j)) (panel h u 1 (d.arm blank)) = 1/2 := by
  rw [panel,identity,identity]
  refine ((standardFlat h u).euclid _ _).trans ?_
  have f : (fun i => (d.middle j i - indicator (d.arm blank) i)^2) =
      fun i => (if i = d.pool blank then (1:ℝ)/4 else 0) +
        (if i = d.pool j then 1/4 else 0) := by
    funext i
    by_cases a : i = d.pool blank
    · subst i
      norm_num [indicator,middle,arm,both,d.pool.injective.eq_iff,Ne.symm e]
    by_cases b : i = d.pool j
    · subst i
      norm_num [indicator,middle,arm,both,d.pool.injective.eq_iff,e]
    by_cases r : i ∈ d.base <;> norm_num [indicator,middle,arm,both,a,b,r]
  rw [f,Finset.sum_add_distrib]
  norm_num

lemma middle_turn (j : J) : schedule h u (d.turn j) (d.middle j) =
    schedule h u 1 (d.middle j) := by
  rw [middle,identity,chart_eq]
  have k : Respects (d.turn j) d.base := by
    intro x y
    rw [view_iff,view_iff]
    exact d.base_shuffle _ _ x y
  have b : Respects (d.turn j) (d.both j) := by
    intro x y
    rw [view_iff,view_iff,d.turn_both]
  exact ((level (family h u).product calibrated_half k).add
    (level (family h u).product calibrated_half b)).smul (by norm_num)

#print axioms separation
#print axioms middle_cost
#print axioms middle_turn
end Deck
end
end Graviterra.Switching
