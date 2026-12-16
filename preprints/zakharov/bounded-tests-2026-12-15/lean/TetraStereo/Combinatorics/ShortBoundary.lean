import TetraStereo.Combinatorics.ShortSizes
import TetraStereo.Combinatorics.ShortCatalogue
import TetraStereo.Combinatorics.ShortDet

/-!
# Two fields, one catalogue of local determinant conditions

The prime bound in this module is for replacing the original predicate
by its determinant formulation. It does not assert that the two fields
agree on satisfiability. All rows of one alternative use the same X.
-/

namespace Zakharov.Short
open ShortDet
open scoped Classical

variable {K : Type} [Field K] {m p : ℕ}

def localCheck (X : Fin m → Fin 5 → K) (R : Finset (Fin m × ℤ)) : Prop :=
  let Y := fun i : ↥R => X i.val.1
  let r := fun i : ↥R => i.val.2
  ∃ j ≤ 6, hasMinor (base Y) j ∧ ¬ hasMinor (aug Y r) (j+1)

theorem match_iff (X : Fin m → Fin 5 → K) (R : Finset (Fin m × ℤ)) :
    matchesRow X R ↔ localCheck X R := by
  let Y := fun i : ↥R => X i.val.1
  let r := fun i : ↥R => i.val.2
  refine Iff.trans ?_ (affine_iff_minor Y r)
  exact ⟨fun ⟨c,u,h⟩ => ⟨c,u,fun i => h i.val i.property⟩,
    fun ⟨c,u,h⟩ => ⟨c,u,fun i hi => h ⟨i,hi⟩⟩⟩

/-- A disjunction over a fixed finite set, with only 5m unknown point coordinates. -/
def feasible (K : Type) [Field K] (m : ℕ) : Prop :=
  ∃ D ∈ catalogue 126 5 (Fin m), ∃ X : Fin m → Fin 5 → K, ∀ R ∈ D, localCheck X R

theorem realization : realizable K m ↔ feasible K m := by
  constructor
  · rintro ⟨T,X,hT⟩
    obtain ⟨D,hD,h⟩ := (catalogue_iff X).mpr ⟨T,hT⟩
    exact ⟨D,hD,X,fun R hr => (match_iff X R).mp (h R hr)⟩
  · rintro ⟨D,hD,X,h⟩
    obtain ⟨T,hT⟩ := (catalogue_iff (n := 126) (k := 5) X).mp
      ⟨D,hD,fun R hr => (match_iff X R).mpr (h R hr)⟩
    exact ⟨T,X,hT⟩

theorem catalogue_cutoff : cost 126 6 < 2^12074 := by decide +kernel

theorem lattice_iff (lo : 2 ≤ m) (hi : m ≤ 126) :
    m ≤ L 5 ↔ feasible ℚ m :=
  lSizes_iff.symm.trans ((lSizes_tree lo hi).trans realization)

theorem finite_field_iff [Fact p.Prime] (hp : 2^12074 < p)
    (lo : 2 ≤ m) (hi : m ≤ 126) : m ≤ weak p 5 ↔ feasible (ZMod p) m :=
  (wSizes_iff Fact.out).symm.trans
    ((wSizes_tree (catalogue_cutoff.trans hp) lo hi).trans realization)

/-- The exact lower endpoint is equivalent to infeasibility at the first open size. -/
theorem forty_two_iff : L 5 = 42 ↔ ¬ feasible ℚ 43 := by
  rw [← lattice_iff (by decide : 2 ≤ 43) (by decide)]
  have h := edel
  omega

theorem stabilization_iff [Fact p.Prime] (hp : 2^12074 < p) :
    weak p 5 = L 5 ↔ ∀ j : ℕ, 43 ≤ j → j ≤ 126 →
      (feasible (ZMod p) j ↔ feasible ℚ j) := by
  simp only [weak_eq_iff (catalogue_cutoff.trans hp),realization]

theorem boundary_iff [Fact p.Prime] (hp : 2^12074 < p) :
    weak p 5 = L 5 ↔ feasible (ZMod p) (L 5) ∧
      (L 5 < 126 → ¬ feasible (ZMod p) (L 5 + 1)) := by
  rw [weak_eq_boundary_iff (catalogue_cutoff.trans hp),realization,realization]

assert_kernel_only match_iff
assert_kernel_only lattice_iff
assert_kernel_only finite_field_iff
assert_kernel_only forty_two_iff
assert_kernel_only stabilization_iff
assert_kernel_only boundary_iff
#print axioms Zakharov.Short.forty_two_iff
#print axioms Zakharov.Short.stabilization_iff
#print axioms Zakharov.Short.boundary_iff

end Zakharov.Short
