import TetraStereo.Combinatorics.GeoFaceCheck10
import TetraStereo.Combinatorics.GeoFaceCheck27
import TetraStereo.Combinatorics.GeoFaceCheck44
import TetraStereo.Combinatorics.GeoFaceCheck61
import TetraStereo.Combinatorics.GeoFaceCheck78
import TetraStereo.Combinatorics.GeoFaceExtension
import TetraStereo.ZakharovEdel

/-! # The large-face exclusion from local layer data

The 375 possible base keys and three local side conditions are the inputs.
Preparing the pair matrices (including pruning, score bounds and apex coverage)
is checked here, together with the previously checked triangle elimination.
-/
namespace Zakharov.Face
open Prepared

set_option maxRecDepth 20000

theorem verified : groups.all batch = true := by
  simp only [groups,List.all_cons,List.all_nil,
    ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,ok39,ok40,ok41,ok42,ok43,ok44,ok45,ok46,ok47,ok48,ok49,ok50,ok51,ok52,ok53,ok54,ok55,ok56,ok57,ok58,ok59,ok60,ok61,ok62,ok63,ok64,ok65,ok66,ok67,ok68,ok69,ok70,ok71,ok72,ok73,ok74,ok75,ok76,ok77,ok78,ok79,ok80,ok81,ok82,ok83,ok84,ok85,ok86,ok87,ok88,ok89,ok90,ok91,ok92,ok93,Bool.and_self]

theorem anchor_count : (groups.map keys).flatten.length = 375 := by decide +kernel

/-- No compatible assignment in these layers can contain 43 points. -/
theorem layers_bound {n key : ℕ} (h : Anchor key)
    (f : Layers n (population key) key) : n ≤ 42 := by
  by_contra! hn
  obtain ⟨_,hg,⟨e⟩⟩ := extend_of_batches verified h f hn
  exact all_checked.excludes hg e hn

/-- The remaining geometric input only has to supply the actual local layer
counts, an oriented maximum face in the lift list and the line/side tests. -/
def Source : Prop :=
  ∀ n, n = L 5 + 1 → Recurs 5 n → 43 ≤ n → n ≤ 45 →
    (∃ t : Tetrahedron n, ∃ i, 19 ≤ (t.f i).val) →
      ∃ k, Anchor k ∧ Nonempty (Layers n (population k) k)

theorem large_faces (h : Source) : LargeFaces tables := by
  intro n eq recurs lo hi ht
  obtain ⟨_,hk,⟨f⟩⟩ := h n eq recurs lo hi ht
  obtain ⟨G,hg,he⟩ := extend_of_batches verified hk f lo
  exact ⟨_,_,G,hg,he⟩

theorem five (geometry : Geometry) (source : Source) : Stabilizes 5 :=
  five_of_geometry geometry (large_faces source) all_checked

assert_kernel_only verified
assert_kernel_only anchor_count
assert_kernel_only layers_bound
assert_kernel_only large_faces
assert_kernel_only five
end Zakharov.Face
