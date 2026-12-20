import TetraStereo.HollowAverkov

namespace Hollow
open Diameter Set

/-- A proper hollow lattice image factors through a hollow image of rank
`d - 1`. Split off one primitive kernel axis. The remaining map is open
and sends lattice points to lattice points. -/
theorem factor_image {d j : ℕ} {P : Set (Space d)} (lt : j < d)
    (g : Space d →ₗ[ℝ] Space j) (onto : g '' Diameter.Lattice d = Diameter.Lattice j)
    (miss : Disjoint (Diameter.Lattice j) (interior (g '' P))) :
    ∃ h : Space d →ₗ[ℝ] Space (d - 1), h '' Diameter.Lattice d = Diameter.Lattice (d - 1) ∧
      Disjoint (Diameter.Lattice (d - 1)) (interior (h '' P)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = j + n + 1 := ⟨d - j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨a, grid, u, hu, fact⟩ := Marked.peel (d := n) g onto
  let h := (LinearMap.fst ℝ (Space (j + n)) ℝ).comp a.toLinearMap
  refine ⟨h, ?_, disjoint_left.mpr ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ((grid x).mpr hx).1
    intro y hy
    refine ⟨a.symm (y, 0), (grid _).mp ?_, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact ⟨hy, 0, by simp⟩
    change (a (a.symm (y, 0))).1 = y
    rw [LinearEquiv.apply_symm_apply]
  intro y hy inside
  obtain ⟨s, hs, _⟩ := Simplex.split_lattice u hu
  have sur : Function.Surjective u := fun z => ⟨s z, hs z⟩
  have eq (x) : u (h x) = g x := fact x
  have im : u '' (h '' P) = g '' P := by simp only [image_image, eq]
  have lat : u y ∈ Diameter.Lattice j := by
    rw [← hu]
    exact mem_image_of_mem _ hy
  apply disjoint_left.mp miss lat
  rw [← im]
  exact (u.isOpenMap_of_finiteDimensional sur).image_interior_subset (h '' P)
    (mem_image_of_mem u inside)

end Hollow
assert_kernel_only Hollow.factor_image
#print axioms Hollow.factor_image
