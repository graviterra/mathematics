import TetraStereo.Combinatorics.PassageLeaves
import TetraStereo.Combinatorics.ColorForm

/-! # Exact independence on the metric closures of any color classes

Even classes meeting every finite prefix can be separated for all the
matrix tests after closure. The support sequences depend on the test.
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

private def two (s t : ℕ → Finset ℕ) (b : Finset ℕ) (k : ℕ) :=
  if b = {0} then s k else if b = {1} then t k else ∅

private lemma apart {s t : ℕ → Finset ℕ} (z : ∀ᶠ k in along, Disjoint (s k) (t k))
    (b c : Finset ℕ) (d : Disjoint b c) :
    ∀ᶠ k in along, Disjoint (two s t b k) (two s t c k) := by
  filter_upwards [z] with k a
  unfold two
  split_ifs <;> subst_vars <;> simp_all [a.symm]

theorem testwise_rational {D : Finset ℕ → Set (Sample h)} (sep : testsSeparate D) :
    BoxTerms.Independent (BlockProgram.products (Series.ownCut (belongs D))) (X).series.target := by
  rintro ⟨m,a⟩ ⟨n,e⟩ _ ⟨⟨b,c,d,l,r⟩,rfl⟩
  obtain ⟨f,u,x⟩ := collect a l
  obtain ⟨g,v,y⟩ := collect e r
  obtain ⟨s,t,z,i,j⟩ := place_countably sep d u v
  have l₀ (w : Sample h) (w' : readout w ∈ generatedBy (localSet s)) :
      Sample.near (two s t) {0} w := by
    apply Sample.near_closure _ _ (D := localSet s) _ w'
    intro a m
    apply (Sample.near_iff _ _ _).mpr
    refine ⟨a,?_,rfl⟩
    simpa [Sample.localTo,localSet,Set.mem_setOf_eq,two] using m
  have l₁ (w : Sample h) (w' : readout w ∈ generatedBy (localSet t)) :
      Sample.near (two s t) {1} w := by
    apply Sample.near_closure _ _ (D := localSet t) _ w'
    intro a m
    apply (Sample.near_iff _ _ _).mpr
    refine ⟨a,?_,rfl⟩
    simpa [Sample.localTo,localSet,two] using m
  have p := (Sample.near_independence (h := h) (two s t) (apart z)).1
  exact p ⟨m,a⟩ ⟨n,e⟩ ⟨_,BlockProgram.matrix a e⟩
    ⟨⟨{0},{1},by simp,x _ i _ _ l₀,y _ j _ _ l₁⟩,rfl⟩

theorem testwise_real {D : Finset ℕ → Set (Sample h)} (sep : testsSeparate D) :
    BoxTerms.Independent (BlockProgram.products (Series.ownReal (belongs D))) (X).series.realRules :=
  (X).series.real_independence _ (testwise_rational sep)

open SignedOrbit in
theorem Streams.closed_products (color : World → ℕ) :
    BoxTerms.Independent (BlockProgram.products (Series.ownReal
      (belongs (fun b => {a | Streams.built color b a})))) (X).series.realRules :=
  testwise_real (Streams.placed_form h color)

#print axioms testwise_rational
#print axioms testwise_real
#print axioms Streams.closed_products
end
end Graviterra.Passage
