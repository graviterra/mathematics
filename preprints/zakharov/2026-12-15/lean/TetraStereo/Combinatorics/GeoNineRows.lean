import TetraStereo.Combinatorics.GeoSolid
import TetraStereo.Combinatorics.GeoTenTransport
import TetraStereo.Combinatorics.GeoThreeNinePlane

/-!
# One choice of three labels works for every bounded row of a nine

The inclusion of full-dimensional images in the model lists is an
explicit premise. Lower ranks and projected arrays need no list.
-/
namespace Zakharov
open Family Finset

theorem nine_rows (models : SolidClassification) (f : Family 3 9) :
    ∃ a b c : Fin 9, ∀ r, f.Global r → ∑ i, r i = 3*(r a + r b + r c) := by
  obtain ⟨k,⟨B⟩⟩ := f.integral_base 0
  have lo := B.positive
  have hi := B.free.dim_le B.mem
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
  · obtain ⟨r,hr,i,j,ne,he⟩ := B.segment
    have le := f.two_levels stable_two hr ne he
    rw [L_two] at le
    omega
  · exact f.plane_corner_sum B.b B.mem B.free B.hollow rfl
  · rcases models B.b B.free.full B.hollow (unit_sites (b:=B.b) B.full_unit (by decide)) with proj | cover
    · obtain ⟨z,hz,hf,ho⟩ := B.project proj
      exact f.plane_corner_sum z hz hf ho rfl
    · obtain ⟨a,b,c,ht⟩ := Ten.common_triple B.full_unit cover
      refine ⟨a,b,c,fun r hr => ht r ?_⟩
      obtain ⟨u,v,hv⟩ := B.span r hr
      exact ⟨1,u,one_ne_zero,v,fun i _ => by rw [one_mul,hv i]⟩

theorem nine_sum (models : SolidClassification) (f : Family 3 9) (r : Row (Fin 9))
    (hr : f.Global r) : (3:ℤ) ∣ ∑ i, r i := by
  obtain ⟨a,b,c,ht⟩ := nine_rows models f
  exact ⟨_,ht r hr⟩

assert_kernel_only nine_rows
assert_kernel_only nine_sum
end Zakharov
