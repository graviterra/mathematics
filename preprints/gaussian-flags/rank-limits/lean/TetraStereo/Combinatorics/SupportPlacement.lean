import TetraStereo.Combinatorics.SupportFamily

/-! # Per-letter support hypotheses for bounded input readings

These conditions concern the original family, before any radial
correction. One pair of support sequences may serve all the tests on
a pair of blocks. Their individual letters can become local at
different stages.
-/
namespace Graviterra.Passage.Family
open Filter RankForcing GridMetric
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Family h ι) (owns : Finset ℕ → ι → Prop)

def PlacedOn (b : Finset ℕ) (p : ℕ → Finset ℕ) : Prop :=
  ∀ i, owns b i → X.length i ≠ 0 → ∀ᶠ k in along, Based (p k) (X.value k i)

def Placements : Prop :=
  ∀ b c : Finset ℕ, Disjoint b c → ∃ p q : ℕ → Finset ℕ,
    (∀ᶠ k in along, Disjoint (p k) (q k)) ∧
      X.PlacedOn owns b p ∧ X.PlacedOn owns c q

theorem placements_suffice (place : X.Placements owns) : X.DisjointTests owns := by
  intro b c d I J u v
  obtain ⟨p,q,z,a,e⟩ := place b c d
  have l : ∀ᶠ k in along, ∀ i ∈ I, Based (p k) (X.value k i) :=
    (eventually_all_finset I).mpr fun i hi => a i (u i hi).1 (u i hi).2
  have r : ∀ᶠ k in along, ∀ j ∈ J, Based (q k) (X.value k j) :=
    (eventually_all_finset J).mpr fun j hj => e j (v j hj).1 (v j hj).2
  filter_upwards [z,l,r] with k dis le ri
  exact ⟨p k,q k,dis,le,ri⟩

theorem exact_boxes (place : X.Placements owns) :
    BoxTerms.Independent (BlockProgram.products (Series.ownCut owns)) X.series.target ∧
    BoxTerms.Independent (BlockProgram.products (Series.ownReal owns)) X.series.realRules := by
  have tests := X.placements_suffice owns place
  exact ⟨X.rational_independence owns tests,X.real_independence owns tests⟩

#print axioms placements_suffice
#print axioms exact_boxes
end
end Graviterra.Passage.Family
