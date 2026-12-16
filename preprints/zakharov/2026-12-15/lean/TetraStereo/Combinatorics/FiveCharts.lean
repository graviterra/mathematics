import TetraStereo.Combinatorics.FivePlanar
import TetraStereo.Combinatorics.GeoFaceGap
import TetraStereo.Combinatorics.GeoTetraFit
import TetraStereo.Combinatorics.GeoNineRows
import TetraStereo.Combinatorics.GeoLineNine

/-!
# Weighted-cover pruning of the spatial chart alternatives

The finite lists in Lean start at zero. The third, eighth and tenth
models of the written study have indices 2, 7 and 9 here.
-/
namespace Zakharov
open Family Cover Ten

theorem three_lists {n : ℕ} {f : Family 5 n} (B : Base f 3) (hn : L 5 < n)
    (cap : L 3 ≤ 9) (hc : Covered (fun i j => B.b j i)) :
    (Fits (fun i j => B.b j i) model2 ∧ n ≤ 44) ∨
    (Fits (fun i j => B.b j i) model7 ∧ Nonempty (Tetra B) ∧ n ≤ 59) ∨
    (Fits (fun i j => B.b j i) model9 ∧ n ≤ 46) := by
  have big := edel
  have dbl : 2 * L 4 ≤ L 5 := dimension_step 4
  obtain ⟨P,hP,fit⟩ := hc
  simp only [models,List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have b := cover0 (B:=B) fit cap (le_refl _)
    omega
  · have b := cover1 (B:=B) fit cap (le_refl _)
    omega
  · have b := cover2 (B:=B) fit cap (le_refl _)
    exact Or.inl ⟨fit,by omega⟩
  · have b := cover3 (B:=B) fit cap (le_refl _)
    omega
  · have b := cover4 (B:=B) fit cap (le_refl _)
    omega
  · have b := cover5 (B:=B) fit cap (le_refl _)
    omega
  · have b := cover6 (B:=B) fit cap (le_refl _)
    omega
  · have b := cover7 (B:=B) fit cap (le_refl _)
    exact Or.inr (Or.inl ⟨fit,B.tetraFit fit,by omega⟩)
  · have b := cover8 (B:=B) fit cap (le_refl _)
    omega
  · have b := cover9 (B:=B) fit cap (le_refl _)
    exact Or.inr (Or.inr ⟨fit,by omega⟩)
  · have b := cover10 (B:=B) fit cap (le_refl _)
    omega
  · have b := cover11 (B:=B) fit cap (le_refl _)
    omega

assert_kernel_only three_lists
end Zakharov
