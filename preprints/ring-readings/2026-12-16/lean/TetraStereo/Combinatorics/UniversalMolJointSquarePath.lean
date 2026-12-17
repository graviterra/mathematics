import TetraStereo.KernelOnly
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# A continuous loop around the boundary of the square

Time zero is the middle of the right edge. During the first unit of
time the point runs through the upper half of the boundary, reaching
the middle of the left edge. The second half is its antipodal image.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square

private noncomputable def clip (z : ℝ) := max (-1) (min 1 z)

private theorem bounded (z : ℝ) : |clip z| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem odd (z : ℝ) : clip (-z) = -clip z := by
  simp only [clip,max_def,min_def]
  split_ifs <;> linarith

private theorem reverse (x y : ℝ) : max (-x) (-y) = -min x y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_left (neg_le_neg h)]
  rw [min_eq_right h,max_eq_right (neg_le_neg h)]

noncomputable def path (t : ℝ) : ℝ × ℝ :=
  (clip (4*|t-1|-2),clip (max (min (4*t) (4*(1-t))) (4*(t-2))))

theorem continuous_path : Continuous path := by
  unfold path clip
  fun_prop

private theorem upper {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    path t = (clip (2-4*t),clip (min (4*t) (4*(1-t)))) := by
  have h := ht.2
  unfold path
  rw [abs_of_nonpos (by linarith : t-1 ≤ 0),
    show 4 * -(t-1)-2 = 2-4*t by linarith,
    max_eq_left (show 4*(t-2) ≤ min (4*t) (4*(1-t)) by
      apply le_min <;> linarith)]

private theorem lower {t : ℝ} (h : 1 ≤ t) :
    path t = (clip (4*t-6),-clip (min (4*(t-1)) (4*(2-t)))) := by
  unfold path
  rw [abs_of_nonneg (by linarith : 0 ≤ t-1),show 4*(t-1)-2 = 4*t-6 by linarith,
    min_eq_right (show 4*(1-t) ≤ 4*t by linarith),
    show 4*(1-t) = -(4*(t-1)) by linarith,show 4*(t-2) = -(4*(2-t)) by linarith,
    reverse,odd]

theorem flip {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    path (2-t) = ((path t).1,-(path t).2) := by
  have h := ht.2
  rw [upper ht,lower (show 1 ≤ 2-t by linarith),
    show 4*(2-t)-6 = 2-4*t by linarith,
    show 2-t-1 = 1-t by linarith,show 2-(2-t) = t by linarith,min_comm]

theorem antipode {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    path (t+1) = -path t := by
  have h := ht.1
  rw [upper ht,lower (show 1 ≤ t+1 by linarith),
    show 4*(t+1)-6 = -(2-4*t) by linarith,odd,
    show t+1-1 = t by linarith,show 2-(t+1) = 1-t by linarith]
  rfl

private theorem top {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    max |(path t).1| |(path t).2| = 1 := by
  rw [upper ht]
  apply le_antisymm (max_le (bounded _) (bounded _))
  dsimp only
  by_cases lo : 4*t ≤ 1
  · apply le_max_of_le_left
    exact (le_max_of_le_right (le_min le_rfl (by linarith)) :
      (1:ℝ) ≤ clip (2-4*t)).trans (le_abs_self _)
  by_cases hi : 3 ≤ 4*t
  · apply le_max_of_le_left
    have h : clip (2-4*t) ≤ -1 := max_le le_rfl (min_le_of_right_le (by linarith))
    exact (show (1:ℝ) ≤ -clip (2-4*t) by linarith).trans (neg_le_abs _)
  apply le_max_of_le_right
  exact (le_max_of_le_right (le_min le_rfl (le_min (by linarith) (by linarith))) :
    (1:ℝ) ≤ clip (min (4*t) (4*(1-t)))).trans (le_abs_self _)

theorem boundary {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 2) :
    max |(path t).1| |(path t).2| = 1 := by
  rcases le_total t 1 with h|h
  · exact top ⟨ht.1,h⟩
  have last := ht.2
  have k : t-1 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have e := antipode k
  rw [sub_add_cancel] at e
  rw [e]
  simpa using top k

theorem closed : path 0 = path 2 := by
  norm_num [path,clip]

assert_kernel_only continuous_path
assert_kernel_only boundary
assert_kernel_only flip
assert_kernel_only antipode
assert_kernel_only closed

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square
