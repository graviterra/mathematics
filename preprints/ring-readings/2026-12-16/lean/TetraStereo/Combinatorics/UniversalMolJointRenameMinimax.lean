import TetraStereo.Combinatorics.UniversalMolJointRenameUpper
import TetraStereo.Combinatorics.UniversalMolJointRenameAttain

/-!
# The sharp distinction between an infimum and an achievable guarantee

The encoder must identify every replay at equality. At zero error the
diameter can be zero. At positive error a bound below four is achievable
exactly when it is at least two and strictly exceeds twice the error
divided by the gain. This excludes the optimal endpoint precisely on
the rising segment of the ordinary minimax curve.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename Moment

variable {L δ r : ℝ}

theorem endpoint_excluded (scale : 0 < L) (lo : L ≤ δ) (hi : δ < 2*L) :
    ¬ Achieves L δ (2*δ/L) := by
  rintro ⟨f,c,g,s,h⟩
  have bound (p q : Map4) (hp : Realizes rows p) (hq : Realizes rows q)
      (gap : 2*δ/L < |major p - major q|) : 2*δ ≤ |f p - f q| := by
    by_contra! lt
    have half : |f p - f q| / 2 < δ := by linarith
    exact gap.not_ge (h.unlabelled c half p q hp hq (by linarith)).1
  obtain ⟨p,q,hp,hq,e,ne⟩ := unattained scale lo hi g bound
  exact ne ((s p q hp hq).mp e)

theorem sharp (scale : 0 < L) (pos : 0 < δ) :
    Achieves L δ r ↔ 4 ≤ r ∨ 2 ≤ r ∧ 2*δ/L < r := by
  constructor
  · rintro ⟨f,c,g,s,h⟩
    have low := replay_lower h c pos
    rcases le_or_gt 4 r with big|small
    · exact .inl big
    refine .inr ⟨low,?_⟩
    have le := (replay_unlabelled scale pos).mp ⟨f,c,g,h⟩
    have room := (le_max_right 2 _).trans ((min_le_iff.mp le).resolve_left small.not_ge)
    rcases room.eq_or_lt with eq|lt
    · have left := (le_div_iff₀ scale).mp (low.trans eq.ge)
      have right := (div_lt_iff₀ scale).mp (eq.trans_lt small)
      subst r
      exact False.elim (endpoint_excluded scale (by linarith) (by linarith) ⟨f,c,g,s,h⟩)
    exact lt
  rintro (big|⟨diam,room⟩)
  · exact limiting scale δ big
  exact tilt scale diam room

theorem sharp_plateau (scale : 0 < L) (pos : 0 < δ) (small : δ < L) :
    Achieves L δ r ↔ 2 ≤ r := by
  rw [sharp scale pos]
  exact ⟨fun h => h.elim (fun hi => by linarith) And.left,fun h =>
    .inr ⟨h,((div_lt_iff₀ scale).mpr (by linarith : 2*δ < 2*L)).trans_le h⟩⟩

theorem sharp_rise (scale : 0 < L) (lo : L ≤ δ) (hi : δ < 2*L) :
    Achieves L δ r ↔ 2*δ/L < r := by
  have a : 2 ≤ 2*δ/L := (le_div_iff₀ scale).mpr (by linarith)
  have b : 2*δ/L < 4 := (div_lt_iff₀ scale).mpr (by linarith)
  rw [sharp scale (scale.trans_le lo)]
  exact ⟨fun h => h.elim (fun e => b.trans_le e) And.right,fun h => .inr ⟨a.trans h.le,h⟩⟩

theorem sharp_ceiling (scale : 0 < L) (hi : 2*L ≤ δ) :
    Achieves L δ r ↔ 4 ≤ r := by
  have a : 4 ≤ 2*δ/L := (le_div_iff₀ scale).mpr (by linarith)
  rw [sharp scale (by linarith : 0 < δ)]
  exact ⟨fun h => h.elim id (fun e => a.trans e.2.le),Or.inl⟩

assert_kernel_only endpoint_excluded
assert_kernel_only sharp
assert_kernel_only sharp_plateau
assert_kernel_only sharp_rise
assert_kernel_only sharp_ceiling
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
