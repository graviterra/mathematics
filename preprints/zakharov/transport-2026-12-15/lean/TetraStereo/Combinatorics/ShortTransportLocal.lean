import Mathlib.Algebra.Algebra.ZMod
import TetraStereo.Combinatorics.ShortTransportEquivalence
import TetraStereo.Combinatorics.ShortTransportFinal

/-!
# The lattice question as a finite problem about affine readings

An affine reading must take prime-field values only on the given
list. The witnessing affine function may depend on the list. For
the unrestricted test all five coordinates are free at every label.
-/
namespace Zakharov.Transport
open Short
variable {p m r : ℕ} [Fact p.Prime]

noncomputable instance extensionAlgebra (p r : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (extension p r) := ZMod.algebra _ _

def LocalTest (p m r : ℕ) [Fact p.Prime] : Prop :=
  ∃ X : Fin m → Fin 5 → extension p r, Readout p X ∧
    ∃ u : Fin r → extension p r, Entries X u

theorem local_iff (hp : 2^1048576 < p) (lo : 2 ≤ m) (hi : m ≤ 126) :
    LocalTest p m r ↔ restricted (extension p r) m r := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr lo
  constructor
  · rintro ⟨X,hX,u,hu⟩
    obtain ⟨T,ht⟩ := tree_of_readout hp (by simpa using hi) hX
    exact ⟨T,X,u,ht,hu⟩
  · rintro ⟨T,X,u,ht,hu⟩
    exact ⟨X,readout_of_tree hp T ht,u,hu⟩

theorem Normal.local_iff (a : Normal m r) (hp : threshold r < p)
    (lo : 2 ≤ m) (hi : m ≤ 126) : LocalTest p m r ↔ m ≤ L 5 :=
  (Transport.local_iff (parts hp).1 lo hi).trans (a.finite_field hp le_rfl lo hi)

theorem local_43 (hp : threshold 89 < p) :
    L 5 = 42 ↔ ¬ LocalTest p 43 89 :=
  (finite_43 hp).trans (not_congr (local_iff (parts hp).1 (by decide) (by decide)).symm)

theorem single_field : L 5 = 42 ↔ ¬ LocalTest (primeAt 89) 43 89 :=
  local_43 (primeAt_spec _).1

theorem local_shortfall (hp : threshold 106 < p) :
    weak p 5 < L 5 ↔ weak p 5 < 53 ∧ LocalTest p (weak p 5 + 1) 106 := by
  have h0 := (parts hp).1
  have lo : 42 ≤ weak p 5 := (le_max_left _ _).trans (Last.five_lower h0)
  rw [shortfall hp]
  refine and_congr_right fun hi => ?_
  exact (local_iff h0 (by omega) (by omega)).symm

omit [Fact p.Prime] in
theorem all_entries {K : Type} [Field K] (le : m*5 ≤ r) (X : Fin m → Fin 5 → K) :
    ∃ u : Fin r → K, Entries X u := by
  let e := (Fintype.equivFin (Fin m × Fin 5)).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card (Fin m × Fin 5) ≤ r by simpa using le))
  let v := fun ij : Fin m × Fin 5 => X ij.1 ij.2
  exact ⟨Function.extend e v 0,fun i j => .inr ⟨e (i,j),(e.injective.extend_apply v 0 (i,j)).symm⟩⟩

theorem unrestricted (hp : threshold r < p) (le : m*5 ≤ r)
    (lo : 2 ≤ m) (hi : m ≤ 126) :
    (∃ X : Fin m → Fin 5 → extension p r, Readout p X) ↔ m ≤ L 5 := by
  have a : Normal m r := by
    intro q _ hq hw
    obtain ⟨X,hx⟩ := (wSizes_iff Fact.out).mpr hw
    obtain ⟨u,hu⟩ := all_entries le X
    exact of_hollow hq lo hi hx hu
  refine Iff.trans ?_ (a.local_iff hp lo hi)
  exact ⟨fun ⟨X,hX⟩ => ⟨X,hX,all_entries le X⟩,fun ⟨X,hX,_⟩ => ⟨X,hX⟩⟩

theorem unrestricted_43 :
    L 5 = 42 ↔ ¬ ∃ X : Fin 43 → Fin 5 → extension (primeAt 215) 215,
      Readout (primeAt 215) X := by
  rw [unrestricted (primeAt_spec _).1 (by decide) (by decide) (by decide)]
  have := edel
  omega

theorem local_max (hp : threshold 630 < p) (lo : 2 ≤ m) (hi : m ≤ 126) :
    (∃ X : Fin m → Fin 5 → extension p 630, Readout p X) ↔ m ≤ L 5 :=
  unrestricted hp (by omega) lo hi

assert_kernel_only local_iff
assert_kernel_only Normal.local_iff
assert_kernel_only single_field
assert_kernel_only local_43
assert_kernel_only local_shortfall
assert_kernel_only unrestricted
assert_kernel_only unrestricted_43
assert_kernel_only local_max
#print axioms Zakharov.Transport.single_field
#print axioms Zakharov.Transport.local_max
#print axioms Zakharov.Transport.unrestricted_43
end Zakharov.Transport
