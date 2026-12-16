import TetraStereo.Combinatorics.ShortExactCapsSpatial
import TetraStereo.Combinatorics.ShortParityCubeCounts
import TetraStereo.Combinatorics.GeoDouble

/-!
# The double tetrahedron cannot give 43 labels in a local chart

Each six-edge tetrahedron obeys the sharp coefficient-two inequality.
The two vertex sets are disjoint and the six midpoint sites coincide.
-/
namespace Zakharov.Transport
open Short Last Finset Ten Cover EmptySimplexPacking
open scoped Classical
variable {q n : ℕ} [Fact q.Prime] {Y : Configuration (Fin n) 3}
    {Z : Fin n → Fin 2 → ZMod q}

theorem model_line (hq : 2^1048576 < q)
    (hg : Flats (fun j i => Y i j)) (hu : Hollow q (Plane.point (reduce q Y) Z))
    (a b c : Ten.Point) (ne : a ≠ b ∧ a ≠ c ∧ b ≠ c) (mid : ∀ j, a j + c j = 2 * b j) :
    pop Y b ≤ limit (pop Y a) (pop Y c) := by
  obtain ⟨h,e⟩ := midpoint hq hu a b c ne mid
  clear hq
  apply le_min (model_pop hg b)
  split <;> omega

theorem model_two (hq : 2^1048576 < q)
    (hg : Flats (fun j i => Y i j)) (hu : Hollow q (Plane.point (reduce q Y) Z))
    (mem : ∀ i, Y i ∈ model2) : n ≤ 42 := by
  let w := fun k => pop Y (site3 k)
  have cnt : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7+w 8+w 9+w 10+w 11+w 12+w 13 = n :=
    count3 Y mem
  have point (k) := model_pop hg (site3 k)
  have l0_4 := model_line hq hg hu (site3 0) (site3 2) (site3 4) (by decide +kernel) (by decide +kernel)
  have l0_10 := model_line hq hg hu (site3 0) (site3 5) (site3 10) (by decide +kernel) (by decide +kernel)
  have l0_12 := model_line hq hg hu (site3 0) (site3 6) (site3 12) (by decide +kernel) (by decide +kernel)
  have l1_3 := model_line hq hg hu (site3 1) (site3 2) (site3 3) (by decide +kernel) (by decide +kernel)
  have l1_9 := model_line hq hg hu (site3 1) (site3 5) (site3 9) (by decide +kernel) (by decide +kernel)
  have l1_13 := model_line hq hg hu (site3 1) (site3 7) (site3 13) (by decide +kernel) (by decide +kernel)
  have l3_9 := model_line hq hg hu (site3 3) (site3 6) (site3 9) (by decide +kernel) (by decide +kernel)
  have l3_13 := model_line hq hg hu (site3 3) (site3 8) (site3 13) (by decide +kernel) (by decide +kernel)
  have l4_10 := model_line hq hg hu (site3 4) (site3 7) (site3 10) (by decide +kernel) (by decide +kernel)
  have l4_12 := model_line hq hg hu (site3 4) (site3 8) (site3 12) (by decide +kernel) (by decide +kernel)
  have l9_13 := model_line hq hg hu (site3 9) (site3 11) (site3 13) (by decide +kernel) (by decide +kernel)
  have l10_12 := model_line hq hg hu (site3 10) (site3 11) (site3 12) (by decide +kernel) (by decide +kernel)
  have c₁ := (ParityCube.tetrahedron (point 0) (point 4) (point 10) (point 12)
    l0_4 l0_10 l0_12 l4_10 l4_12 l10_12).1
  have c₂ := (ParityCube.tetrahedron (point 1) (point 3) (point 9) (point 13)
    l1_3 l1_9 l1_13 l3_9 l3_13 l9_13).1
  dsimp only [w] at cnt
  clear hq
  omega

assert_kernel_only model_line
assert_kernel_only model_two
end Zakharov.Transport
