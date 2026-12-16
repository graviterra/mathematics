import TetraStereo.Combinatorics.GeoPyramid

/-!
# The surviving geometric problems in dimension five

A plane projection of a full three-row array is different from a
maximal two-row base. The proof keeps this distinction explicit.
-/
namespace Zakharov
open Family Cover Ten

variable {n : ℕ} {f : Family 5 n}

def Residual (B : Base f 3) :=
  Projects B.b ∨
  (Fits (fun i j => B.b j i) model7 ∧ n ≤ 59 ∧
    ∃ P : Tetra B, FailedTest P.counts) ∨ Pinned B

theorem reduce_spatial (models : SolidClassification) (B : Base f 3) (hn : L 5 < n)
    (hd : SpatialDefect B) : Residual B := by
  rcases models B.b B.free.full hd.hollow (lt_of_lt_of_le (show 8 < 11 by decide) hd.sites) with p | hc
  · exact Or.inl p
  rcases three_lists B hn (three_eq models).le hc with ⟨fit,_⟩ | ⟨fit,⟨P⟩,le⟩ | ⟨fit,_⟩
  · exact False.elim (hn.not_ge ((double_bound B models fit).trans edel))
  · exact Or.inr (Or.inl ⟨fit,le,P,hd.rejected P⟩)
  · exact Or.inr (Or.inr (pin B hn models fit))

theorem five_remaining (h : ¬ Stabilizes 5) :
    ¬ SolidClassification ∨
    ∃ g : Family 5 (L 5+1), ∃ B : Base g 3, SpatialDefect B ∧ Residual B := by
  by_cases models : SolidClassification
  · obtain ⟨g,B,hd⟩ := five_rank_three (three_eq models).le h
    exact Or.inr ⟨g,B,hd,reduce_spatial models B (Nat.lt_succ_self _) hd⟩
  · exact Or.inl models

/-- A sufficient list of explicit geometric obligations. All four arguments
remain premises. In the tetrahedral case it suffices to find one valid
chart for each relevant base. -/
theorem five_of_solid_cases (models : SolidClassification)
    (projected : ∀ g : Family 5 (L 5+1), ∀ B : Base g 3, Projects B.b → False)
    (tetra : ∀ g : Family 5 (L 5+1), ∀ B : Base g 3, ¬ Projects B.b →
      Fits (fun i j => B.b j i) model7 → L 5 + 1 ≤ 59 →
        ∃ P : Tetra B, P.counts.Valid)
    (pyramid : ∀ g : Family 5 (L 5+1), ∀ B : Base g 3, ¬ Projects B.b → ¬ Pinned B) :
    Stabilizes 5 := by
  by_contra h
  obtain ⟨g,B,_,hs⟩ := (five_remaining h).resolve_left (not_not.mpr models)
  have np := projected g B
  rcases hs with p|⟨fit,le,_⟩|pin
  · exact np p
  · obtain ⟨P,hv⟩ := tetra g B np fit le
    exact Nat.not_succ_le_self _ ((P.bound hv).trans edel)
  · exact pyramid g B np pin

assert_kernel_only reduce_spatial
assert_kernel_only five_remaining
assert_kernel_only five_of_solid_cases
end Zakharov
