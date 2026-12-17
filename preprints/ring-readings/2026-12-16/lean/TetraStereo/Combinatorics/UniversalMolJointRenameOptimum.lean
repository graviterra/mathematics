import TetraStereo.Combinatorics.UniversalMolJointRenameAttainClass
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldReplayNoise

/-!
# Every invariant optimizer on the rising segment is a longest diagonal

Only algebraic-coordinate replays enter the noise test. Equality in
the sharp positive-error bound forces the formula on every valid
real pose. The sign and additive offset remain free.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename Moment

theorem optimum {f : Map4 → ℝ} {L δ : ℝ} (scale : 0 < L)
    (lo : L ≤ δ) (hi : δ < 2*L)
    (cont : ContinuousOn f (Realizes rows))
    (inv : ∀ p q, Realizes rows p → Realizes rows q → Related ringGroup p q → f p = f q) :
    (Gain f L ∧ ReplayBound ordered f δ (2*δ/L)) ↔
    ∃ k c, |k| = L ∧ ∀ p, Realizes rows p → f p = k*major p+c := by
  have a : 2 ≤ 2*δ/L := (le_div_iff₀ scale).mpr (by linarith)
  have b : 2*δ/L < 4 := (div_lt_iff₀ scale).mpr (by linarith)
  let lock := affine_iff scale a b inv
  constructor
  · rintro ⟨g,h⟩
    refine lock.mp ⟨g,?_⟩
    intro p q hp hq gap
    rw [mul_div_cancel₀ _ scale.ne']
    by_contra! lt
    have half : |f p - f q| / 2 < δ := by linarith
    exact gap.not_ge (h.unlabelled cont half p q hp hq (by linarith)).1
  intro data
  refine ⟨(lock.mpr data).1,?_⟩
  obtain ⟨k,c,e,h⟩ := data
  intro p q hp hq close
  rw [h p hp.fit,h q hq.fit,add_sub_add_right_eq_sub,← mul_sub,abs_mul,e] at close
  simp only [ordered,Prod.dist_eq,Real.dist_eq,max_le_iff]
  refine ⟨(le_div_iff₀ scale).mpr (by rwa [mul_comm]),?_⟩
  obtain ⟨i,j,l⟩ := (sorted_range _ _).mp ⟨p,hp.fit,rfl,rfl⟩
  obtain ⟨s,t,u⟩ := (sorted_range _ _).mp ⟨q,hq.fit,rfl,rfl⟩
  rw [abs_le]
  constructor <;> linarith only [i,j,l,s,t,u,a]

assert_kernel_only optimum
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
