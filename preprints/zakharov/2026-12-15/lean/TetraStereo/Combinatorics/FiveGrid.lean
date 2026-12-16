import TetraStereo.Combinatorics.GridSolid
import TetraStereo.Combinatorics.FiveRange

/-! Numerical consequences of the verified spatial classification.
No completeness assumption about the projection table enters these bounds. -/
namespace Zakharov
open Family Slice.Spatial.Grid

theorem three_exact : L 3 = 9 := three_eq solid

theorem grid_window (bad : ¬ Stabilizes 5) : 42 ≤ L 5 ∧ L 5 ≤ 45 :=
  numerical_window solid bad

theorem above_window (h : 46 ≤ L 5) : Stabilizes 5 := by
  by_contra bad
  have := (grid_window bad).2
  omega

theorem excess_bound {n : ℕ} (large : L 5 < n) (recurring : Recurs 5 n) : n ≤ 46 := by
  obtain ⟨f⟩ := family_iff.mpr recurring
  rcases f.alternatives large with ⟨B,_⟩|⟨B,hd⟩
  · exact (large.not_ge (planar_bound three_exact.le B)).elim
  obtain ⟨fit,_⟩ := tetra_only solid B large hd
  obtain ⟨P,hp,_⟩ := B.unlisted solid (lt_of_le_of_lt edel large) fit
  have cap := (all_faces solid B large P hp).1
  have small := Actual.at_most_46 (P.lines solid hp) (by
    intro a b c d h
    rw [P.face_mass h]
    exact cap d)
  rwa [P.reassemble] at small

theorem eventual_range :
    ∃ M, ∀ p ≥ M, p.Prime → L 5 ≤ weak p 5 ∧ weak p 5 ≤ max (L 5) 46 := by
  have no : ¬ Recurs 5 (max (L 5) 46 + 1) := by
    intro r
    have := excess_bound (by omega) r
    omega
  unfold Recurs at no
  push Not at no
  obtain ⟨M,hM⟩ := no
  obtain ⟨B,hB⟩ := eventual_lower 5
  refine ⟨max M B,fun p hp pr => ⟨hB p (by omega) pr,?_⟩⟩
  by_contra! h
  exact hM p (by omega) pr (restrict_size (show max (L 5) 46 + 1 ≤ weak p 5 by omega)
    (weakAttained pr 5))

theorem five_of_table (tables : FinalTable) : Stabilizes 5 :=
  five_of_arrays solid (fun _ h => h.listed_of_final tables)

assert_kernel_only three_exact
assert_kernel_only grid_window
assert_kernel_only above_window
assert_kernel_only excess_bound
assert_kernel_only eventual_range
assert_kernel_only five_of_table
end Zakharov
