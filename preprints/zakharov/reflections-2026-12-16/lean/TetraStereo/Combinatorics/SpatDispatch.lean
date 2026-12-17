import TetraStereo.Combinatorics.SpatPlanar0
import TetraStereo.Combinatorics.SpatPlanar1
import TetraStereo.Combinatorics.SpatPlanar2
import TetraStereo.Combinatorics.SpatPlanar3

/-!
# Five horizontal layouts for all remaining spatial configurations

The one-interior-point triangle is settled by the corner cases.
Every other surviving array has an interior unimodular triangle, with
up to two additional prescribed interior sites in the same coordinates.
-/
namespace Zakharov.Slice.Spatial
open Family

theorem dispatch (k : Kind) (ne : k ≠ .strip) : Dispatched k := by
  cases k with
  | strip => contradiction
  | triangle => exact horizontal0
  | compact t ht =>
    rcases ht with rfl|rfl|rfl
    · exact horizontal1
    · exact horizontal2
    · exact horizontal3

theorem classification (test : ChartTest) : SolidClassification := by
  intro m b hf ho count
  rcases shaped hf ho count with sol|⟨M,ok,k,ne,mem⟩
  · exact sol
  obtain ⟨t,cert⟩ := dispatch k ne
  apply M.pull ok
  exact t.sound test (M.full ok hf) (M.hollow ok ho)
    (by rw [M.siteCount_eq ok]; exact count) _ _
    (fun i => TinyArea.mem ne (mem i)) (by simp) cert

assert_kernel_only dispatch
assert_kernel_only classification
end Zakharov.Slice.Spatial
