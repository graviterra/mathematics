import TetraStereo.Combinatorics.UniversalMolJointRenameArchive
import TetraStereo.Combinatorics.UniversalMolJointRenameMinimax

/-!
# The same sharp law for all replayable poses in arbitrary frames
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename Moment

def Guarantee (f : Map4 → ℝ) (δ r : ℝ) :=
  ∀ p q, Replays rows p → Replays rows q → |f p - f q| ≤ 2*δ →
    |major p - major q| ≤ r ∧ |minor p - minor q| ≤ r

theorem guarantee_iff {f : Map4 → ℝ} (sep : Separates f) (δ r : ℝ) :
    Guarantee f δ r ↔ ReplayBound ordered f δ r := by
  constructor
  · intro h p q hp hq e
    simpa only [ordered,Prod.dist_eq,Real.dist_eq,max_le_iff] using h p q hp.1 hq.1 e
  intro h p q hp hq e
  obtain ⟨a,x,s⟩ := Archive.representative hp
  obtain ⟨b,y,t⟩ := Archive.representative hq
  have u := of_proper ringGroup s
  have v := of_proper ringGroup t
  rw [(sep p a hp x.1).mpr u,(sep q b hq y.1).mpr v] at e
  obtain ⟨pa,pb⟩ := sorted_of_related u
  obtain ⟨qa,qb⟩ := sorted_of_related v
  rw [pa,pb,qa,qb]
  simpa only [ordered,Prod.dist_eq,Real.dist_eq,max_le_iff] using h a b x y e

theorem minimax {L δ r : ℝ} (scale : 0 < L) (pos : 0 < δ) :
    (∃ f, ContinuousOn f (Realizes rows) ∧ Gain f L ∧ Separates f ∧ Guarantee f δ r) ↔
      4 ≤ r ∨ 2 ≤ r ∧ 2*δ/L < r := by
  rw [← sharp scale pos,Achieves]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun s => guarantee_iff s δ r

theorem perfect {L : ℝ} (scale : 0 < L) :
    ∃ f, ContinuousOn f (Realizes rows) ∧ Gain f L ∧ Separates f ∧ Guarantee f 0 0 := by
  obtain ⟨f,c,g,s,h⟩ := exact_zero scale
  exact ⟨f,c,g,s,(guarantee_iff s 0 0).mpr h⟩

assert_kernel_only guarantee_iff
assert_kernel_only minimax
assert_kernel_only perfect
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
