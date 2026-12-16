import TetraStereo.Combinatorics.GeoSliceTriangleChart

/-!
# The triangle case of the width-two slice

The height-one section lies in the standard doubled triangle. Shear
the two bottom minima to zero. Opposite pairs bound the sum of the
two outer triangular sizes by four. Balanced sizes permit projection.
Unbalanced sizes fit either the simplex or the pyramid.
-/
namespace Zakharov.Slice
open Family Finset
open scoped Classical

theorem triangle {n : ℕ} {b : Fin 3 → Row (Fin n)} (x y z : Row (Fin n))
    (hf : Full ![x,y,z])
    (ha : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ,
      ∀ i, ![x,y,z] j i = c + ∑ l, a l * b l i)
    (back : ∀ l, Generated (fun i => ![x i,y i,z i]) (fun _ => True) (b l))
    (range : ∀ i, 0 ≤ z i ∧ z i ≤ 2)
    (bot : ∃ i, z i = 0) (top : ∃ i, z i = 2)
    (mid : ∀ i, z i = 1 → 0 ≤ x i ∧ 0 ≤ y i ∧ x i + y i ≤ 2)
    (pair : ∀ i j, z i = 0 → z j = 2 →
      0 ≤ x i + x j ∧ 0 ≤ y i + y j ∧ x i + y i + x j + y j ≤ 4) :
    Projects b ∨ Ten.Covered (fun i l => b l i) := by
  let S := univ.filter fun i => z i = 0
  obtain ⟨a,ha₀⟩ := bot
  have mem (i) : i ∈ S ↔ z i = 0 := by simp [S]
  have someS : S.Nonempty := ⟨a,(mem a).mpr ha₀⟩
  obtain ⟨p,hp,minX⟩ := S.exists_min_image x someS
  obtain ⟨q,hq,minY⟩ := S.exists_min_image y someS
  let u := x p
  let v := y q
  let X := shift x z u
  let Y := shift y z v
  have cases (i) : z i = 0 ∨ z i = 1 ∨ z i = 2 := by have := range i; omega
  have nn (i) : 0 ≤ X i ∧ 0 ≤ Y i := by
    rcases cases i with lo|e|hi
    · simpa [X,Y,shift,lo,u,v,sub_eq_add_neg] using
        (show 0 ≤ x i - x p ∧ 0 ≤ y i - y q from
          ⟨sub_nonneg.mpr (minX i ((mem i).mpr lo)),sub_nonneg.mpr (minY i ((mem i).mpr lo))⟩)
    · simpa [X,Y,shift,e] using And.intro (mid i e).1 (mid i e).2.1
    · have hx := (pair p i ((mem p).mp hp) hi).1
      have hy := (pair q i ((mem q).mp hq) hi).2.1
      simp [X,Y,shift,hi,u,v]
      omega
  have m (i) (hi : z i = 1) : X i + Y i ≤ 2 := by
    simpa [X,Y,shift,hi] using (mid i hi).2.2
  obtain ⟨r,hr,maxXY⟩ := S.exists_max_image (fun i => X i + Y i) someS
  let k := X r + Y r
  have lower (i) (hi : z i = 0) : X i + Y i ≤ k := maxXY i ((mem i).mpr hi)
  have upper (i) (hi : z i = 2) : X i + Y i ≤ 4 - k := by
    have eq := (mem r).mp hr
    have le := (pair r i eq hi).2.2
    simp [k,X,Y,shift,hi,eq]
    omega
  have lo : 0 ≤ k := add_nonneg (nn r).1 (nn r).2
  obtain ⟨t,ht⟩ := top
  have hi : k ≤ 4 := by have := upper t ht; have := nn t; omega
  by_cases even : k = 2
  · left
    refine shifted_project hf ha u v (fun i => ⟨(nn i).1,(nn i).2,?_⟩)
    change X i + Y i ≤ 2
    rcases cases i with l|e|h
    · exact (lower i l).trans even.le
    · exact m i e
    · have := upper i h
      omega
  · exact Or.inr (triangle_fit x y z back u v range nn k lo hi even lower m upper)

assert_kernel_only triangle
end Zakharov.Slice
