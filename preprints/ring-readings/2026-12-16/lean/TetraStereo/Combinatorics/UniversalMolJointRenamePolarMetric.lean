import TetraStereo.Combinatorics.UniversalMolJointRenamePolarPair

/-!
# Exact metric and error transport for the two real roots of unity

Errors in the two evaluations are measured in the same fixed numerical
units as the squared diagonals. We compare candidates in the sorted
diagonal metric, without assuming that decoded noisy data are feasible.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep.Polar
open HexagonStrip HexagonCage Source.Four Source.Four.Fold

private theorem diamond (x y : ℝ) :
    4 * max |x| |y| = |2 * (x+y)| + |2 * (y-x)| := by
  apply le_antisymm
  · rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    have a := le_abs_self (2 * (x+y))
    have b := neg_le_abs (2 * (x+y))
    have c := le_abs_self (2 * (y-x))
    have d := neg_le_abs (2 * (y-x))
    apply max_le
    · rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
        linarith only [a,d]
      rw [abs_of_nonpos h]
      linarith only [b,c]
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
      linarith only [a,c]
    rw [abs_of_nonpos h]
    linarith only [b,d]
  have a := abs_le.mp (le_max_left |x| |y|)
  have b := abs_le.mp (le_max_right |x| |y|)
  rcases le_total 0 (2 * (x+y)) with u|u <;>
    rcases le_total 0 (2 * (y-x)) with v|v <;>
    (first | rw [abs_of_nonneg u] | rw [abs_of_nonpos u]) <;>
    (first | rw [abs_of_nonneg v] | rw [abs_of_nonpos v]) <;>
    linarith only [a.1,a.2,b.1,b.2]

variable {p q : Map4} {η : ℝ}

theorem isometry (hp : UnitEdges p) (hq : UnitEdges q) :
    4 * max |major p - major q| |minor p - minor q| =
      |signal ringGroup 1 p - signal ringGroup 1 q| +
      |signal ringGroup (-1) p - signal ringGroup (-1) q| := by
  rw [diamond,positive_read hp,positive_read hq,negative_read hp,negative_read hq]
  congr 2 <;> ring

theorem compatible (hp : UnitEdges p) (hq : UnitEdges q)
    (s : |signal ringGroup 1 p - signal ringGroup 1 q| ≤ 2 * η)
    (d : |signal ringGroup (-1) p - signal ringGroup (-1) q| ≤ 2 * η) :
    max |major p - major q| |minor p - minor q| ≤ η := by
  linarith only [isometry hp hq,s,d]

theorem estimate (hp : UnitEdges p) {s d : ℝ}
    (hs : |signal ringGroup 1 p - s| ≤ η)
    (hd : |signal ringGroup (-1) p - d| ≤ η) :
    max |major p - (s-8-d)/4| |minor p - (s-8+d)/4| ≤ η/2 := by
  rw [(decode hp).1,(decode hp).2,max_le_iff,abs_le,abs_le]
  rw [abs_le] at hs hd
  constructor <;> constructor <;> linarith only [hs.1,hs.2,hd.1,hd.2]

assert_kernel_only isometry
assert_kernel_only compatible
assert_kernel_only estimate

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep.Polar
