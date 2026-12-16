import TetraStereo.Combinatorics.SmallSpatialCovers

/-!
# A parity obstruction to saturating the spatial cover

In the third dilate of the standard tetrahedron each site lies on exactly
three of the eighteen lines parallel to tetrahedron edges that contain
at least three sites.
Nine of these lines can be selected so that every site lies on an even
number of the selected lines. Their total mass is therefore even, so the
nine bounds of nine cannot all be sharp. This is independent of L(4).
-/
namespace Zakharov.Last
open Cover Ten Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private def selectedLines : List Ticket := [
  ⟨1,1,1,![1,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,0],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,3],![![1],![0],![-1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,0],![![1],![0],![0]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,0,0],![![0],![0],![1]],[![0],![1],![2],![3]]⟩]

private def otherLines : List Ticket := [
  ⟨1,1,1,![1,0,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,3,0],![![1],![-1],![0]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,1,2],![![1],![0],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,0],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,3],![![0],![1],![-1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,0,2],![![1],![0],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,0],![![0],![1],![0]],[![0],![1],![2],![3]]⟩]

private theorem tetra_incidence : model7.all (fun p => decide
    (weight p selectedLines + weight p otherLines = 3 ∧
      weight p selectedLines % 2 = 0)) = true := by
  decide +kernel

variable {n : ℕ} {b : Fin 3 → Row (Fin n)}

theorem tetra_sharp (hg : Flats b) (hf : Fits (fun i l => b l i) model7) : n ≤ 53 := by
  obtain ⟨Y,mem,gen⟩ := hf
  have hs : (∑ i, weight (Y i) selectedLines) ≤ 81 :=
    hg.total (Y:=Y) gen selectedLines (by decide +kernel)
  have ho : (∑ i, weight (Y i) otherLines) ≤ 81 :=
    hg.total (Y:=Y) gen otherLines (by decide +kernel)
  have inc (i : Fin n) : weight (Y i) selectedLines + weight (Y i) otherLines = 3 ∧
      weight (Y i) selectedLines % 2 = 0 :=
    of_decide_eq_true (List.all_eq_true.mp tetra_incidence _ (mem i))
  have ht : (∑ i, weight (Y i) selectedLines) + (∑ i, weight (Y i) otherLines) = n*3 := by
    rw [← sum_add_distrib, sum_congr rfl (fun i _ => (inc i).1)]
    simp
  have he : 2 ∣ ∑ i, weight (Y i) selectedLines :=
    Finset.dvd_sum fun i _ => Nat.dvd_of_mod_eq_zero (inc i).2
  omega

theorem spatial_sharp (hg : Flats b) (hc : Ten.Covered (fun i l => b l i))
    (hd : 2 * L 4 < n) (hn : 42 < n) : n ≤ 53 := by
  rcases spatial_window hg hc hd hn with ⟨_,h⟩|⟨hf,_⟩|⟨_,h⟩
  · omega
  · exact tetra_sharp hg hf
  · omega

assert_kernel_only tetra_sharp
assert_kernel_only spatial_sharp
#print axioms Zakharov.Last.spatial_sharp
end Zakharov.Last
