import TetraStereo.Combinatorics.FiveSpatial
import TetraStereo.Combinatorics.GeoProjected
import TetraStereo.Combinatorics.GeoApex
import TetraStereo.Combinatorics.GeoActualFit

/-!
# Reduction to a large unlisted face in the dilated standard tetrahedron
-/
namespace Zakharov
open Family Cover Ten
variable {n : ℕ} {f : Family 5 n}

theorem tetra_only (h : SolidClassification) (B : Base f 3)
    (hn : L 5 < n) (hd : SpatialDefect B) :
    Fits (fun i l => B.b l i) model7 ∧ n ≤ 59 := by
  have fit : Fits (fun i l => B.b l i) model7 := by
    rcases reduce_spatial h B hn hd with p|⟨fit,_⟩|pin
    · exact (hn.not_ge (projected_bound h B p)).elim
    · exact fit
    · exact pyramid_tetra B (four21 h) pin
  have b := cover7 (B:=B) fit (three_eq h).le (le_refl _)
  have dbl : 2 * L 4 ≤ L 5 := dimension_step 4
  exact ⟨fit, by omega⟩

def MissingLift (B : Base f 3) :=
  ∃ P : Tetra B, Pulls B P.coord ∧ ∃ a b c d, Face.Distinct a b c d ∧
    19 ≤ (P.counts.face a b c d).mass ∧ ¬ (P.counts.face a b c d).Listed

theorem five_gap (bad : ¬ Stabilizes 5) :
    ¬ SolidClassification ∨
    ∃ g : Family 5 (L 5+1), ∃ B : Base g 3, SpatialDefect B ∧
      ¬ Projects B.b ∧ Fits (fun i l => B.b l i) model7 ∧
      L 5 + 1 ≤ 59 ∧ MissingLift B := by
  by_cases h : SolidClassification
  · obtain ⟨g,B,hd⟩ := five_rank_three (three_eq h).le bad
    obtain ⟨fit,le⟩ := tetra_only h B (Nat.lt_succ_self _) hd
    exact Or.inr ⟨g,B,hd,projected h g B,fit,le,B.unlisted h (Nat.succ_le_succ edel) fit⟩
  · exact Or.inl h

theorem five_of_two (h : SolidClassification)
    (lifts : ∀ g : Family 5 (L 5+1), ∀ B : Base g 3, SpatialDefect B →
      ¬ Projects B.b → Fits (fun i l => B.b l i) model7 → L 5 + 1 ≤ 59 → ¬ MissingLift B) :
    Stabilizes 5 := by
  by_contra bad
  obtain ⟨g,B,hd,np,fit,le,miss⟩ := (five_gap bad).resolve_left (not_not.mpr h)
  exact lifts g B hd np fit le miss

assert_kernel_only tetra_only
assert_kernel_only five_gap
assert_kernel_only five_of_two
end Zakharov
