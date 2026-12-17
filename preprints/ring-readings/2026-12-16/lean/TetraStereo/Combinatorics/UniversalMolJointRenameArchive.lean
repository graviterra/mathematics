import TetraStereo.Combinatorics.UniversalMolJointSquareFoldReplay

/-!
# A replay has a representative with algebraic Cartesian coordinates

A translation or rotation may introduce transcendental coordinates.
Pinning the complete invariant vector preserves the entire proper
class while the algebraic witness routine changes the frame.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Archive
open HexagonStrip HexagonCage Universal Moment

variable {n : ℕ} {cs : List (Constraint (Fin n))} {p : Fin n → V}

theorem representative (h : Replays cs p) :
    ∃ q, Exact cs q ∧ Proper p q := by
  choose g spec using fun j => Hinge.alg_exact (feature j) (replay_features h j)
  have valid := ((replays_iff _ _).mp h).1
  have matchRow (q : Fin n → V) :
      (Formula.all (labels n) g).Holds (encode q) ↔ Proper p q := by
    simp only [Formula.holds_all,spec,feature_eval,decode_encode,labels_full,true_implies,
      ← values_iff,funext_iff]
    exact forall_congr' fun _ => eq_comm
  obtain ⟨q,hq,e,a⟩ := replay_refine valid ((matchRow p).mpr ((values_iff _ _).mp rfl))
  exact ⟨q,⟨hq,a⟩,(matchRow q).mp e⟩

assert_kernel_only representative
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Archive
