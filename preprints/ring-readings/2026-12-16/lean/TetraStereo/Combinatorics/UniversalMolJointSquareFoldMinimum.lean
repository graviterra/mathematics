import TetraStereo.Combinatorics.UniversalMolJointSquareFoldWidth
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldEdge

/-!
# One scalar never suffices for a subgroup of the cycle symmetries

The two reflection types and the entire ring group admit a globally
continuous pair. The same lower bound applies when only rotations of
the labels are available.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename

theorem no_scalar_subgroup {G : Scheme 4}
    (sub : ∀ g ∈ G.moves, g ∈ ringGroup.moves)
    {f : Map4 → ℝ} (cont : ContinuousOn f (Realizes rows)) :
    ¬ ∀ p q, Realizes rows p → Realizes rows q → f p = f q → Related G p q := by
  intro h
  apply no_scalar cont
  intro p q hp hq e
  obtain ⟨g,hg,m⟩ := h _ _ hp hq e
  exact ⟨g,sub g hg,m⟩

theorem no_scalar_rotations {f : Map4 → ℝ} (cont : ContinuousOn f (Realizes rows)) :
    ¬ ∀ p q, Realizes rows p → Realizes rows q → f p = f q → Related rotations p q := by
  refine no_scalar_subgroup ?_ cont
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact (mem_cycles _).mpr ⟨false,k,rfl⟩

theorem no_scalar_edge {f : Map4 → ℝ} (cont : ContinuousOn f (Realizes rows)) :
    ¬ ∀ p q, Realizes rows p → Realizes rows q → f p = f q → Related edgeGroup p q := by
  refine no_scalar_subgroup ?_ cont
  intro g hg
  change g ∈ [id,edgeFlip] at hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact ringGroup.identity
  exact ringGroup.comp ((mem_cycles _).mpr ⟨false,1,rfl⟩) ((mem_cycles _).mpr ⟨true,0,rfl⟩)

theorem reflection_pairs :
    (Continuous diagonals ∧ Identifies mirror diagonals) ∧
    (Continuous bend ∧ Identifies edgeGroup bend) ∧
    (Continuous polynomial ∧ Identifies ringGroup polynomial) :=
  ⟨⟨diagonals_exact.1,fun p q hp hq => diagonals_exact.2 p
    (subset_closure hp) q (subset_closure hq)⟩,
   bend_exact,polynomial_continuous,fun _ _ hp hq => polynomial_iff (edges hp) (edges hq)⟩

assert_kernel_only no_scalar_subgroup
assert_kernel_only no_scalar_rotations
assert_kernel_only no_scalar_edge
assert_kernel_only reflection_pairs

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
