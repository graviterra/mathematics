import TetraStereo.Combinatorics.FiveFrontier
import TetraStereo.Combinatorics.GeoBranch
import TetraStereo.Combinatorics.GeoFlag
import TetraStereo.Combinatorics.GeoCommon
import TetraStereo.Combinatorics.GeoPlaneOrient

/-!
# Eliminating the entire planar branch under the three-dimensional cap

The binary row on the exceptional side is needed on the parent even
though it is constant on each child. The two five-label corners exclude
a simultaneous extension in the two other local planes. This permits
a four-patch lift without a classification of the 21-label sides.
-/
namespace Zakharov
open Family
variable {n : ℕ} {f : Family 5 n}

theorem Family.Branch.bound {B : Base f 2} (F : Branch B) : n ≤ L 5 := by
  have sep := B.separated F.tri F.S F.P F.z F.T F.U F.s0 F.s1 F.pp F.m0 F.m2 F.nz
    (fun g _ => ⟨(F.gain g).1,(F.gain g).2.1⟩)
  exact f.flagLift B.b B.mem B.free F.S F.P F.z F.T F.U F.hz F.nz F.sub F.child
    F.gain F.cover sep

theorem planar_bound (cap : L 3 ≤ 9) (B : Base f 2) : n ≤ L 5 := by
  by_contra! hn
  obtain ⟨D,ht,hs,hp⟩ := B.orient hn cap
  obtain ⟨F⟩ := D.branch cap ht hs hp
  exact hn.not_ge F.bound

theorem five_rank_three (cap : L 3 ≤ 9) (h : ¬ Stabilizes 5) :
    ∃ f : Family 5 (L 5+1), ∃ B : Base f 3, SpatialDefect B := by
  obtain ⟨f,⟨B,_⟩|s⟩ := five_frontier h
  · exact False.elim (Nat.not_succ_le_self _ (planar_bound cap B))
  · exact ⟨f,s⟩

/-- In the witness model it suffices to settle the spatial case at the
first exceptional size, once the three-dimensional bound is supplied. -/
theorem five_of_spatial (cap : L 3 ≤ 9)
    (spatial : ∀ f : Family 5 (L 5+1), ∀ B : Base f 3, SpatialDefect B →
      ∃ Y : Configuration (Fin (L 5+1)) 5, UnitConfig Y) : Stabilizes 5 := by
  by_contra h
  obtain ⟨f,B,hs⟩ := five_rank_three cap h
  obtain ⟨Y,hY⟩ := spatial f B hs
  exact Nat.not_succ_le_self _ (le_csSup (lBounded 5)
    (show L 5+1 ∈ lSizes 5 from ⟨Y,hY⟩))

assert_kernel_only Family.Branch.bound
assert_kernel_only planar_bound
assert_kernel_only five_rank_three
assert_kernel_only five_of_spatial
end Zakharov
