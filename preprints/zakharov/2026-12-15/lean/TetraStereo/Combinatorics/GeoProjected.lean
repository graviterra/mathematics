import TetraStereo.Combinatorics.GeoProjectSide

/-!
# No spatial counterexample projects onto a hollow polygon

The projected pair consists of independent global rows. It need not
generate the global rows. The lifting argument always uses the original
rank-three base.
-/
namespace Zakharov
open Family Family.Plane

theorem projected_bound (models : SolidClassification) {n : ℕ} {f : Family 5 n}
    (B : Base f 3) (p : Projects B.b) : n ≤ L 5 := by
  by_contra! hn
  obtain ⟨b,hb,fre,ho⟩ := B.project p
  obtain ⟨x,y,hx,hy,ht⟩ := project_shape (three_eq models).le hn b hb fre ho
  obtain ⟨i,ix,iy⟩ := ht.2.1
  obtain ⟨j,jx,jy⟩ := ht.2.2.1
  obtain ⟨t,tx,ty⟩ := ht.2.2.2
  have swap : Triangle y x := by
    refine ⟨?_,⟨i,iy,ix⟩,⟨t,ty,tx⟩,⟨j,jy,jx⟩⟩
    intro k
    have := ht.1 k
    omega
  let z := fun k => 2 - (x k + y k)
  have hz : f.Global z := by
    have both : f.Global (fun i => x i+y i) := by simpa [Global] using linear hx hy 1 1
    simpa only [Global,one_mul,neg_one_mul,sub_eq_add_neg] using linear (f.const_global 2) both 1 (-1)
  have other : Triangle x z := by
    refine ⟨?_,⟨t,tx,by simp [z,tx,ty]⟩,⟨j,jx,by simp [z,jx,jy]⟩,⟨i,ix,by simp [z,ix,iy]⟩⟩
    intro k
    have := ht.1 k
    unfold z
    omega
  apply hn.not_ge
  refine f.threePatches B.b B.mem B.free
    ![fun i => y i = 0,fun i => x i = 0,fun i => z i = 0] ?_ ?_
  · intro w hw
    rcases edge ht (B.project_agrees hw hx) (B.project_agrees hw hy) with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,fun i => sub_eq_zero.mpr (h i).symm⟩
  · intro l
    fin_cases l
    · exact B.project_side models hn hx hy ht
    · exact B.project_side models hn hy hx swap
    · exact B.project_side models hn hx hz other

theorem projected (h : SolidClassification) (g : Family 5 (L 5+1)) (B : Base g 3)
    (p : Projects B.b) : False :=
  Nat.not_succ_le_self _ (projected_bound h B p)

assert_kernel_only projected_bound
assert_kernel_only projected
end Zakharov
