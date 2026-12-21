import TetraStereo.Combinatorics.ProductReading
import TetraStereo.Combinatorics.LossAlphabetReplication
import TetraStereo.Combinatorics.ProductTests

/-! # Product layouts for unequal positive copy counts -/
namespace Graviterra.LossGrid.Join
open Fintype CubeAdapt Radix SignedSelection Passage AlphabetPlacement GridMetric
  RankForcing RankForcing.Table
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
    (c : Clock) {d : ℕ} (A : Fin d → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (q : Fin d → ℕ)

abbrev copies (i : Fin d) := Fin (q i) → A i

variable (v : ∀ i k, Fin (c.width k (card (copies A q i))) ↪ ℕ)
    (sep : ∀ k, Pairwise fun i j => Disjoint (Finset.univ.map (v i k)) (Finset.univ.map (v j k)))

def pos (j : Index q) (k : ℕ) : Fin (c.width k (card (A j.1))) ↪ ℕ :=
  row c (fun _ : Fin (q j.1) => A j.1) (v j.1) j.2 k

include sep in
theorem copies_disjoint (k : ℕ) :
    Pairwise fun i j => Disjoint (Finset.univ.map (pos c A q v i k))
      (Finset.univ.map (pos c A q v j k)) := by
  rintro ⟨i,r⟩ ⟨j,t⟩ ne
  by_cases e : i = j
  · subst j
    exact disjoint c (fun _ : Fin (q i) => A i) (v i) k (i := r) (j := t)
      (by rintro rfl; exact ne rfl)
  have sub (s : Index q) : Finset.univ.map (pos c A q v s k) ⊆ Finset.univ.map (v s.1 k) := by
    intro y p
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp p
    exact Finset.mem_map.mpr
      ⟨Bundle.port (order c (fun _ : Fin (q s.1) => A s.1) k) s.2 x,Finset.mem_univ _,rfl⟩
  exact Disjoint.mono (sub ⟨i,r⟩) (sub ⟨j,t⟩) (sep k e)

theorem reverse_tests {κ : Type} {f g : κ → Sample h} (e : Sample.AllTests f g) :
    Sample.AllTests g f :=
  ⟨⟨fun a => (e.columns.1 a).symm,fun a => (e.columns.2 a).symm⟩,
    ⟨fun a => (e.expressions.1 a).symm,fun a => (e.expressions.2 a).symm⟩⟩

#print axioms copies_disjoint
#print axioms reverse_tests
end
end Graviterra.LossGrid.Join
