import TetraStereo.Combinatorics.CubicDouble
import TetraStereo.Combinatorics.PairBound
import TetraStereo.Combinatorics.PairReserveCost

/-! # Private points at the 124-vertex endpoint

At most one support can have two private points. Such a support cannot
share an exact two-carrier point with any other support. Every other
nontrivial support reserves a distinct parity not used by any vertex.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}


theorem single_or_double (hf : Peak b F) (size : 1 < F.card) :
    (∃! q, Site b F q) ∨ Doubled b F := by
  obtain ⟨x,rep⟩ := hf.1
  have hx := full_site hf rep size
  by_cases d : Doubled b F
  · exact .inr d
  exact .inl ⟨x,hx,fun y hy => by_contra fun ne => d ⟨y,x,hy,hx,ne⟩⟩

theorem doubled_exclusive (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (df : Doubled b F) (hg : Peak b G) (fg : F ≠ G) :
    (∀ x, ¬ Shared b F G x) ∧
    (1 < G.card → (∃! y, Site b G y) ∧
      ∀ y, Site b G y → vertexColor b (parity y) = ∅) := by
  constructor
  · intro x shared
    obtain ⟨q,r,hq,hr,ne⟩ := df
    exact ne ((shared_counts ho hu hn hq.peak hg fg shared).2.1.unique hq hr)
  intro size
  have uniq := (single_or_double hg size).resolve_right
    (fun dg => fg (doubled_unique ho hu hn df dg))
  exact ⟨uniq,fun _ h => h.empty_of_unique hu uniq⟩

theorem private_exception (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) :
    ∃ E : Finset (Fin n), (E = ∅ ∨ Doubled b E) ∧
      ∀ G, Peak b G → 1 < G.card → E ≠ G →
        (∃! y, Site b G y) ∧ ∀ y, Site b G y → vertexColor b (parity y) = ∅ := by
  by_cases d : ∃ F, Doubled b F
  · obtain ⟨F,df⟩ := d
    exact ⟨F,.inr df,fun _ hg size fg => (doubled_exclusive ho hu hn df hg fg).2 size⟩
  refine ⟨∅,.inl rfl,?_⟩
  intro G hg size _
  have uniq := (single_or_double hg size).resolve_right (fun dg => d ⟨G,dg⟩)
  exact ⟨uniq,fun _ h => h.empty_of_unique hu uniq⟩

assert_kernel_only doubled_exclusive
assert_kernel_only private_exception
#print axioms Zakharov.Lattice.private_exception
end Zakharov.Lattice
