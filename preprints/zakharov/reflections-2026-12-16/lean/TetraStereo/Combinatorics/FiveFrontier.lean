import TetraStereo.Combinatorics.WidePin
import TetraStereo.Combinatorics.WideTetra
import TetraStereo.Combinatorics.WideObstructions
import TetraStereo.Combinatorics.GeoClassSimplex

/-!
# A necessary alternative for any failure of dimension-five stabilization

The two outcomes below are deductions from a hypothetical failure. No
classification of hollow three-polytopes or numerical upper bound for L(3)
is used. The sharper planar counts explicitly require L(3) ≤ 9.
-/
namespace Zakharov
open Family Finset
open scoped Classical

theorem through_four (d : ℕ) (h : d ≤ 4) : Stabilizes d := by
  interval_cases d
  · exact stable_zero
  · exact stable_one
  · exact stable_two
  · exact stable_three
  · exact stable_four

namespace Family
variable {n : ℕ} {f : Family 5 n}

structure PlanarDefect (B : Base f 2) : Prop where
  side : ∃ I x, Thin B I x
  shape : ∃ x y, Plane.Frame (B.b 0) (B.b 1) x y ∧ Plane.Triangle x y ∧
    Plane.Midpoints x y ∧ (L 3 ≤ 9 →
      n = 43 ∧ L 3 = 9 ∧ L 4 = 21 ∧ L 5 = 42 ∧ ExceptionalTriangle x y)

def FailedTest (X : Face.Chart) :=
  ∃ a b c d, Face.Distinct a b c d ∧
    ((X.face a b c d).tests = false ∨
      (19 ≤ (X.face a b c d).mass ∧ ¬ (X.face a b c d).Listed))

theorem Tetra.failed {B : Base f 3} (P : Tetra B) (hn : L 5 < n) :
    FailedTest P.counts := by
  unfold FailedTest
  by_contra! h
  have good : P.counts.Valid := by
    intro a b c d hd
    have q := h a b c d hd
    exact ⟨by simpa using q.1,q.2⟩
  exact hn.not_ge ((P.bound good).trans edel)

theorem Tetra.four_deficient {B : Base f 3} (P : Tetra B) (hn : L 5 < n)
    (corners : Corners P.c) (centers : ∀ j, InLattice P.c j)
    (back : ∀ j k, Generated (tetraCoord P.c) (facet P.c j) (B.b k)) :
    ∀ j, ¬ f.TwoGain B.b (facet P.c j) :=
  B.facet_deficient P.c P.total P.forward hn
    (fun j => B.facet_gain P.c P.total j corners (centers j) (back j))

structure SpatialDefect (B : Base f 3) : Prop where
  hollow : HollowImage B.b
  wide : ∀ a : Fin 3 → ℤ, (∃ j, a j ≠ 0) → ∀ c p q : ℤ,
    ¬∀ i, c + ∑ l, a l * B.b l i = p ∨ c + ∑ l, a l * B.b l i = q
  sites : 11 ≤ #(univ.image (fun i l => B.b l i))
  few : #(peaks B.b) ≤ 8
  many : 4 ≤ #(f.essential B.b)
  rejected : ∀ P : Tetra B, FailedTest P.counts
  localize : ∀ P : Tetra B, ∀ w : Comparison (Fin n), (∀ j, w.agrees (B.b j)) →
    ∃ j, w.On (facet P.c j)
  deficient : ∀ P : Tetra B, (∀ j, ∃ r, f.data (facet P.c j) r ∧
    ¬ Generated (fun i k => B.b k i) (facet P.c j) r) → ∀ j, ¬ f.TwoGain B.b (facet P.c j)

theorem alternatives (f : Family 5 n) (hn : L 5 < n) :
    (∃ B : Base f 2, PlanarDefect B) ∨ (∃ B : Base f 3, SpatialDefect B) := by
  have h43 : 42 < n := lt_of_le_of_lt edel hn
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin];omega)
  obtain ⟨k,⟨B⟩⟩ := f.integral_base ⟨0,by omega⟩
  have h := base_range B stable_four hn
  rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
  · obtain ⟨x,y,fr,ht,hm⟩ := B.triangle stable_three stable_four hn
    exact Or.inl ⟨B,B.thin hn,x,y,fr,ht,hm,fun cap => B.pin hn cap fr ht hm⟩
  · exact Or.inr ⟨B,B.hollow,B.no_two stable_four hn,B.eleven hn,
      peak_bound B.b,B.four hn,fun P => P.failed hn,
      fun P => B.facet_cover P.c P.total P.forward,
      fun P => B.facet_deficient P.c P.total P.forward hn⟩

end Family

theorem five_frontier (h : ¬ Stabilizes 5) :
    ∃ f : Family 5 (L 5+1),
      (∃ B : Base f 2, PlanarDefect B) ∨ (∃ B : Base f 3, SpatialDefect B) := by
  obtain ⟨f,_⟩ := failure h
  exact ⟨f,f.alternatives (Nat.lt_succ_self _)⟩

/-- With the three-dimensional upper bound, the numerical exception is
necessary even before considering the geometry of the two nine-label layers. -/
theorem rank_three_only (h : ¬ Stabilizes 5) (cap : L 3 ≤ 9)
    (ne : L 4 ≠ 21 ∨ L 5 ≠ 42) :
    ∃ f : Family 5 (L 5+1), ∃ B : Base f 3, SpatialDefect B := by
  obtain ⟨f,⟨B,hB⟩|s⟩ := five_frontier h
  · obtain ⟨_,_,_,_,_,hp⟩ := hB.shape
    obtain ⟨_,_,h4,h5,_⟩ := hp cap
    exact False.elim (ne.elim (fun k => k h4) (fun k => k h5))
  · exact ⟨f,s⟩

assert_kernel_only through_four
assert_kernel_only Family.Tetra.failed
assert_kernel_only Family.Tetra.four_deficient
assert_kernel_only Family.alternatives
assert_kernel_only five_frontier
assert_kernel_only rank_three_only
end Zakharov
