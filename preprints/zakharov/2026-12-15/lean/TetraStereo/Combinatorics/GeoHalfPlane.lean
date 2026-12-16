import TetraStereo.Combinatorics.GeoHalfGrid
import TetraStereo.Combinatorics.GeoHalfAxes
import TetraStereo.Combinatorics.GeoHalfHigh

/-!
# Covering a hollow half-integral planar array

Work in the doubled lattice. Choose a direction of shortest width,
use a shear and possibly a reflection to normalize two extreme labels,
then use every even interior line in the remaining small widths.
-/
namespace Zakharov.Slice
open Family

def flip : Move :=
  ⟨![![0,1,0],![1,0,0],![0,0,1]],![0,0,0],![![0,1,0],![1,0,0],![0,0,1]]⟩

theorem half_plane : HalfClassification := by
  intro m p hf ho
  obtain ⟨M,inv,fixZ,x,y,ex,ey,_,hh,o,t,w,_,oy,width,range,ox,dx,half,minimal⟩ :=
    half_axes p hf ho
  have origin : 0 ≤ x o ∧ x o ≤ 1 ∧ 0 ≤ y o ∧ y o ≤ 1 := by omega
  have fit : Half.Fits x y := by
    by_cases small : y t ≤ 2
    · refine ⟨flip,by decide +kernel,fun q => by simp [flip,Move.apply,Fin.sum_univ_succ],
        .strip,fun i => ?_⟩
      have hi := range i
      simp [accept,flip,Move.twice,Move.apply,Fin.sum_univ_succ]
      omega
    have minX : ∃ i j, w ≤ x j-x i := by simpa using minimal 1 0 (by decide)
    have minY : ∃ i j, w ≤ (y j-x j)-(y i-x i) := by
      obtain ⟨i,j,h⟩ := minimal (-1) 1 (by decide)
      refine ⟨i,j,?_⟩
      linarith
    have short := HalfHollow.high hh range origin width dx half minX minY
    exact Half.solve_box Half.narrow_cases (half_line hh) range width dx half short origin
      (lt_of_not_ge small) minimal
  obtain ⟨N,invN,fixN,k,inside⟩ := fit
  refine ⟨M.stack N,M.stack_ok N inv invN,M.stack_fix N fixZ fixN,k,fun i => ?_⟩
  rw [M.stack_twice N fixZ,M.stack_twice N fixZ,ex,ey]
  exact inside i

theorem cover_three_layers {m : ℕ} {b : Fin 3 → Row (Fin m)}
    (hf : Full b) (ho : HollowImage b) (h : Narrow b ∨ ThreeLayers b) : solved b :=
  layer_solved half_plane hf ho h

theorem of_wide (h : WideClassification) : SolidClassification :=
  classification half_plane h

assert_kernel_only half_plane
assert_kernel_only cover_three_layers
assert_kernel_only of_wide
end Zakharov.Slice
