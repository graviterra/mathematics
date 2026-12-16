import TetraStereo.Combinatorics.FiveTetra
import TetraStereo.Combinatorics.GeoPairEdge
import TetraStereo.Combinatorics.GeoActualShadow
import TetraStereo.Combinatorics.GeoSliceReduction

/-!
# Reducing dimension five to two statements about integer arrays

Neither premise below mentions stabilization, primes or recurring families.
The first is a geometric classification. The second is an explicit
implication about projections of at most twenty labels in twelve models.
-/
namespace Zakharov
open Family Cover Ten
variable {n : ℕ} {f : Family 5 n}

/-- All four actual facets admit the bounded lift test whenever
they have at least nineteen labels. -/
theorem all_faces (h : SolidClassification) (B : Base f 3) (hn : L 5 < n)
    (P : Tetra B) (hp : Pulls B P.coord) :
    (∀ j, mass (facet P.c j) ≤ 20) ∧
    (∀ a b c d, Face.Distinct a b c d → 19 ≤ (P.counts.face a b c d).mass →
      Shadow (P.counts.face a b c d)) := by
  have edge := P.edges_of_size hp hn (three_eq h).le
  exact ⟨P.mass_twenty h hp hn edge,fun _ _ _ d hd lo =>
    P.shadow h hp hd hn lo (P.no_full hp hn edge d)⟩

def LiftTable := ∀ t : Face.Facet, Shadow t → t.Listed

theorem reduction (bad : ¬ Stabilizes 5) :
    ¬ SolidClassification ∨ ∃ t : Face.Facet, Shadow t ∧ ¬ t.Listed := by
  by_cases h : SolidClassification
  · obtain ⟨g,B,_,_,_,_,P,hp,a,b,c,d,hd,lo,miss⟩ :=
      (five_gap bad).resolve_left (not_not.mpr h)
    exact Or.inr ⟨_,(all_faces h B (Nat.lt_succ_self _) P hp).2 a b c d hd lo,miss⟩
  · exact Or.inl h

theorem five_of_arrays (h : SolidClassification) (lifts : LiftTable) : Stabilizes 5 := by
  by_contra bad
  obtain ⟨t,s,no⟩ := (reduction bad).resolve_left (not_not.mpr h)
  exact no (lifts t s)

theorem five_of_slices (plane : Slice.HalfClassification)
    (wide : Slice.WideClassification) (lifts : LiftTable) : Stabilizes 5 :=
  five_of_arrays (Slice.classification plane wide) lifts

assert_kernel_only all_faces
assert_kernel_only reduction
assert_kernel_only five_of_arrays
assert_kernel_only five_of_slices
end Zakharov
