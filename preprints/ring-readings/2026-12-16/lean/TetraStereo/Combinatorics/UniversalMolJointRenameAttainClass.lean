import TetraStereo.Combinatorics.UniversalMolJointRenameAttainAffine

/-!
# Classification of optimal invariant readings

For every threshold r in [2,4), among readings invariant under the
cycle group, exactly two families achieve the gain-limited separation
bound. Both are affine in the larger squared diagonal with full gain
and arbitrary offset, differing only in the choice of sign.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename

theorem affine_iff {f : Map4 → ℝ} {L r : ℝ} (scale : 0 < L) (plateau : 2 ≤ r)
    (small : r < 4)
    (inv : ∀ p q, Realizes rows p → Realizes rows q → Related ringGroup p q → f p = f q) :
    (Gain f L ∧ ∀ p q, Realizes rows p → Realizes rows q →
      r < |major p - major q| → L*r ≤ |f p - f q|) ↔
    ∃ k c, |k| = L ∧ ∀ p, Realizes rows p → f p = k*major p+c := by
  constructor
  · rintro ⟨gain,bound⟩
    obtain ⟨k,c,eq,h⟩ := affine_sample scale plateau small gain bound
    refine ⟨k,c,eq,fun p hp => ?_⟩
    have ord : Ordered (major p) (minor p) := (sorted_range _ _).mp ⟨p,hp,rfl,rfl⟩
    obtain ⟨fit,a,b⟩ := ordered_sample ord
    exact (inv _ _ hp fit ((sorted_iff (edges hp) (edges fit)).mpr
      ⟨a.symm,b.symm⟩)).trans (h _ _ ord)
  rintro ⟨k,c,eq,h⟩
  have dist (p q : Map4) (hp : Realizes rows p) (hq : Realizes rows q) :
      |f p-f q| = L*|major p-major q| := by
    rw [h p hp,h q hq,add_sub_add_right_eq_sub,← mul_sub,abs_mul,eq]
  constructor
  · intro a b u v hab huv
    rw [dist _ _ (sample_spec hab).1 (sample_spec huv).1]
    have g := gain_longest scale a b u v hab huv
    rwa [longest,longest,← mul_sub,abs_mul,abs_of_pos scale] at g
  intro p q hp hq lt
  rw [dist _ _ hp hq]
  exact mul_le_mul_of_nonneg_left lt.le scale.le

assert_kernel_only affine_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
