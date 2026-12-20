import TetraStereo.Combinatorics.PassageBits

/-! # Matrix independence for the full metric closures

Local representatives may change with the reading. Simultaneous
disjointness is needed only for the two block sequences being compared.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication
open scoped NNReal
noncomputable section

variable {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "E" => realized S
local notation "X" => universeOf h
local notation "G" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

theorem restrict_products {Λ : Type} {s t : Finset ℕ → Λ → Prop} {R : Rules Λ}
    (m : ∀ b l, s b l → t b l) (d : BoxTerms.Independent (BlockProgram.products t) R) :
    BoxTerms.Independent (BlockProgram.products s) R := by
  have grow {n : ℕ} {b : Finset ℕ} (a : Term Λ n) :
      BlockProgram.onBlock s b a → BlockProgram.onBlock t b a := by
    induction a with
    | zero | all => exact id
    | gen i => exact m b i
    | meet _ _ x y | join _ _ x y => exact fun e => ⟨x e.1,y e.2⟩
    | push _ _ x | pull _ _ x => exact x
  rintro a b z ⟨⟨I,J,u,v,w⟩,e⟩
  exact d a b z ⟨⟨I,J,u,grow _ v,grow _ w⟩,e⟩

def belongs (D : Finset ℕ → Set (Sample h)) (b : Finset ℕ) (a : Sample h) :=
  readout a ∈ generatedBy (D b)

theorem closure_products (D : Finset ℕ → Set (Sample h)) (p : Finset ℕ → ℕ → Finset ℕ)
    (dis : ∀ b c : Finset ℕ, Disjoint b c → ∀ᶠ k in along, Disjoint (p b k) (p c k))
    (locality : ∀ b, ∀ a ∈ D b, Sample.near p b a) :
    BoxTerms.Independent (BlockProgram.products (Series.ownCut (belongs D))) (X).series.target ∧
    BoxTerms.Independent (BlockProgram.products (Series.ownReal (belongs D))) (X).series.realRules := by
  have m : ∀ b a, belongs D b a → Sample.near p b a :=
    fun b _ e => Sample.near_closure p b (locality b) e
  have u := Sample.near_independence (h := h) p dis
  exact ⟨restrict_products (fun b l e => m b l.1 e) u.1,
    restrict_products (fun b l e => m b l.1 e) u.2⟩

#print axioms restrict_products
#print axioms closure_products
end
end Graviterra.Passage
