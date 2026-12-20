import TetraStereo.Combinatorics.LossGridCode

/-! # The exact cost and ordinary limit of two block schedules

The expansion into bits counts each difference once per bit of its
digit. The clock then replaces that integer multiplicity divided by
the sample count by the base-two logarithm of the digit radix.
-/
namespace Graviterra.LossGrid
open Radix FrameRoute Filter Topology Fintype
noncomputable section
variable {m N : ℕ} (c : Clock)

theorem scores_cost (k : ℕ) (b : Fin m → ℕ) (hb : ∑ i, b i = N) (x y : Fin m → ℝ) :
    ∑ j, (repeatLoss b hb (fun i => envelope c (x i) k) j -
      repeatLoss b hb (fun i => envelope c (y i) k) j)^2 =
    ∑ i, ((b i : ℝ) / c.n k) * (x i - y i)^2 := by
  change ∑ j, (envelope c (x (slots b hb j).1) k - envelope c (y (slots b hb j).1) k)^2 = _
  rw [expanded_sum b hb (fun i => (envelope c (x i) k - envelope c (y i) k)^2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [envelope,envelope,← sub_div,div_pow,Real.sq_sqrt (positive c k).le]
  ring

theorem scores_limit (d : Fin m → ℕ) (pos : ∀ i, 1 < d i) (x y : Fin m → ℝ) :
    Tendsto (fun k => ∑ i, ((c.width k (d i) : ℝ) / c.n k) * (x i - y i)^2)
      atTop (𝓝 (∑ i, rate (d i) * (x i - y i)^2)) := by
  apply tendsto_finset_sum
  intro i _
  exact (width_rate c (d i) (Nat.zero_lt_of_lt (pos i))).mul_const _

#print axioms scores_cost
#print axioms scores_limit
end
end Graviterra.LossGrid
