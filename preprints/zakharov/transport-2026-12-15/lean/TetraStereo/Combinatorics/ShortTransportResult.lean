import TetraStereo.Combinatorics.ShortTransportCriterion
import TetraStereo.Combinatorics.ShortTransportAnchor
import TetraStereo.Combinatorics.ShortTransportLimit

/-!
# The two maxima as finite affine reading problems, without a size cap

Even for local readings 127 labels are impossible. Translate one label
to the origin and transport the remaining 630 entries simultaneously.
The same test tree would give a prime-field configuration of size 127.
-/
namespace Zakharov.Transport
open Short
variable {p m : ℕ} [Fact p.Prime]

theorem local_bound {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]
    (hp : threshold 630 < p) {X : Fin m → Fin 5 → K} (h : Readout p X) : m ≤ 126 := by
  by_contra! bad
  let f := Fin.castLEEmb (show 127 ≤ m from bad)
  obtain ⟨T,ht⟩ := tree_127 (parts hp).1 (h.restrict f)
  letI : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  obtain ⟨Y,hy⟩ := anchor (parts hp).2 (X ∘ f)
  exact impossible_127 T Y (fit_127 T _ Y ht hy)

theorem local_lattice (hp : threshold 630 < p) :
    (∃ X : Fin m → Fin 5 → extension p 630, Readout p X) ↔ m ≤ L 5 := by
  have lo : 2 ≤ L 5 := (show 2 ≤ 42 by decide).trans edel
  by_cases hm : 2 ≤ m
  · refine ⟨fun ⟨X,hX⟩ => (local_max hp hm (local_bound hp hX)).mp ⟨X,hX⟩,
      fun h => (local_max hp hm (h.trans MomentFive.lattice_bound_five)).mpr h⟩
  have le : m ≤ 2 := Nat.le_of_not_ge hm
  obtain ⟨X,hX⟩ := (local_max hp (m := 2) le_rfl (by decide)).mpr lo
  exact iff_of_true ⟨_,hX.restrict (Fin.castLEEmb le)⟩ (le.trans lo)

theorem maxima (hp : threshold 630 < p) :
    ((∃ X : Fin m → Fin 5 → extension p 630, Readout p X) ↔ m ≤ Geometric.polytopeMax 5) ∧
    ((∃ X : Fin m → Fin 5 → extension p 630, Global p X) ↔ m ≤ weak p 5) := by
  rw [Geometric.polytopeMax_eq]
  exact ⟨local_lattice hp,global_max _⟩

theorem descent_iff (hp : threshold 630 < p) :
    weak p 5 = L 5 ↔ ∀ n : ℕ, ∀ X : Fin n → Fin 5 → extension p 630,
      Readout p X → ∃ Y : Fin n → Fin 5 → extension p 630, Global p Y := by
  constructor
  · intro h n X hx
    exact (global_max _).mpr (((local_lattice hp).mp ⟨X,hx⟩).trans h.ge)
  · intro h
    obtain ⟨X,hx⟩ := (local_lattice hp (m := L 5)).mpr le_rfl
    obtain ⟨Y,hy⟩ := (global_max (extension p 630) (m := weak p 5)).mpr le_rfl
    exact le_antisymm ((local_lattice hp).mp ⟨Y,hy.local_reading⟩)
      ((global_max _).mp (h _ X hx))

theorem prescribed (m : ℕ) :
    (∃ X : Fin m → Fin 5 → extension (primeAt 630) 630, Readout (primeAt 630) X) ↔
      m ≤ L 5 := local_lattice (primeAt_spec _).1

assert_kernel_only local_bound
assert_kernel_only local_lattice
assert_kernel_only maxima
assert_kernel_only descent_iff
assert_kernel_only prescribed
#print axioms Zakharov.Transport.local_bound
#print axioms Zakharov.Transport.maxima
#print axioms Zakharov.Transport.descent_iff
#print axioms Zakharov.Transport.prescribed
end Zakharov.Transport
