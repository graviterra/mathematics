import TetraStereo.Combinatorics.GeoApexBottom
import TetraStereo.Combinatorics.GeoClassPlus

/-!
# The exceptional pyramid reduces to the size-three simplex

No enumeration of support subsets is needed. A missing edge allows a
shear. Three occupied edges give three gains and the bottom has two
more independent directions, contradicting the intrinsic size bound.
-/
namespace Zakharov.Cover
open Family Ten
open scoped Classical
variable {n : ℕ} {f : Family 5 n}

theorem pyramid_tetra (B : Base f 3)
    (full : ∀ g : Family 4 21, ∀ k, Base g k → k = 4) (h : Pinned B) :
    Fits (fun i j => B.b j i) model7 := by
  obtain ⟨hn,_,hl,Y,mem,hp,bot,_,top,occ⟩ := h
  by_contra no
  have edges (k : Fin 3) : ∃ i, slant Y k i ∧ Y i 2 = 0 := by
    by_contra empty
    exact no (shear_fit mem hp k empty)
  have lo : n ≤ L 5 := by
    refine f.threePlus (d:=3) B.b B.mem B.free (slant Y) ?_
      (fun k => slant_gain hp top occ k (edges k))
    intro w hw
    rcases pyramid_cover mem hp w hw with hs|hz
    · exact Or.inl hs
    · exact Or.inr ⟨floorFace Y,hz,floor_gain hp bot top full⟩
  omega

assert_kernel_only pyramid_tetra
end Zakharov.Cover
