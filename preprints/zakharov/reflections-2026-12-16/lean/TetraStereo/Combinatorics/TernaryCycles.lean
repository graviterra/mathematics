import TetraStereo.Combinatorics.TernaryCurve

/-! # Shared heights across signed links

The tight-cycle arithmetic uses the integer normalization from the written
height theorem. The last result applies directly to the original unit test
in any dimension, without cycle or projection hypotheses.
-/

namespace Zakharov.LinkHeight
open Finset

/-- In normalized units, U is the top sum, W the drop available
by choosing the bottom on every doubled edge. A doubled axis
occupies both endpoints of the allowed interval. -/
theorem double_axis {k doubles U W : ℕ}
    (gap : doubles ≤ W) (lo : W < U) (hi : U < k)
    (tight : k = doubles + 2) : 2 * U - W = k ∧ W = doubles := by
  omega

theorem absent_axis {k doubles U W : ℕ}
    (gap : doubles ≤ W) (lo : W ≤ U) (hi : U ≤ k)
    (tight : k = doubles) : 2 * U - W = k ∧ W = doubles := by
  omega

/-- The singleton axis is taken as the bottom by reflecting the
normalization when necessary. Every tight opposite pair has the same
sum of the two fiber mid-heights, in doubled units. -/
theorem single_axis_pair {U W : ℕ}
    (gap : 1 ≤ W) (lo : W < U) (hi : U ≤ 2) :
    2 * U - W = 3 ∧ W = 1 := by
  omega

/-- A triangle of single edges cannot average to the middle of a doubled
axis in the normalized coordinates. -/
theorem triangle_offset (U : ℤ) : 2 * U ≠ 3 := by omega

/-- Coprime cycles of lengths two and three with the same average
give a forbidden comparison. No disjointness is required. -/
theorem pair_triangle {ι : Type} {d : ℕ} {A : Configuration ι d}
    (unit : UnitConfig A) (a b x y z : ι) (distinct : a ≠ b)
    (common : ∀ j, 3 * (A a j + A b j) = 2 * (A x j + A y j + A z j)) :
    False := by
  let labels : Fin 5 → ι := ![a,b,x,y,z]
  let weights : Fin 5 → ℤ := ![-1,-1,1,1,1]
  have mass : ∑ i, weights i = 1 := by
    norm_num [weights,Fin.sum_univ_succ]
  let w : Comparison ι :=
    ⟨5,labels,⟨0,1,distinct⟩,Fin 5,labels,fun i => ⟨i,rfl⟩,weights,mass⟩
  apply unit w
  intro j
  change ∑ i, A (labels i) j = (5 : ℤ) * ∑ i, weights i * A (labels i) j
  norm_num [labels,weights,Fin.sum_univ_succ]
  linarith [common j]

assert_kernel_only double_axis
assert_kernel_only absent_axis
assert_kernel_only single_axis_pair
assert_kernel_only triangle_offset
assert_kernel_only pair_triangle
#print axioms Zakharov.LinkHeight.pair_triangle
end Zakharov.LinkHeight
