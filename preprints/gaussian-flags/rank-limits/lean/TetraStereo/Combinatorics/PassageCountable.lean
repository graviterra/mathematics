import TetraStereo.Combinatorics.PassageProducts

/-! # One diagonal placement for countably many approximants

The comparison is local to the two finite matrix tests. Even if
neither whole source block can be placed at once, each test draws
on only countably many finite approximations.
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

def testsSeparate (D : Finset ℕ → Set (Sample h)) :=
  ∀ b c : Finset ℕ, Disjoint b c → ∀ I J : Finset (Sample h),
    (∀ i ∈ I, i ∈ D b) → (∀ j ∈ J, j ∈ D c) →
    ∀ᶠ k in along, ∃ s t : Finset ℕ, Disjoint s t ∧
      (∀ i ∈ I, Based s (i.atStage k)) ∧ (∀ j ∈ J, Based t (j.atStage k))

def localSet (s : ℕ → Finset ℕ) : Set (Sample h) :=
  {i | ∀ᶠ k in along, Based (s k) (i.atStage k)}

def From (D : Set (Sample h)) (f : ℕ → Finset (Sample h)) :=
  Monotone f ∧ ∀ n, ∀ i ∈ f n, i ∈ D

lemma place_countably {D : Finset ℕ → Set (Sample h)} (sep : testsSeparate D)
    {b c : Finset ℕ} (d : Disjoint b c) {f g : ℕ → Finset (Sample h)}
    (x : From (D b) f) (y : From (D c) g) :
    ∃ s t : ℕ → Finset ℕ, (∀ᶠ k in along, Disjoint (s k) (t k)) ∧
      (∀ n, ∀ i ∈ f n, i ∈ localSet s) ∧ (∀ n, ∀ j ∈ g n, j ∈ localSet t) := by
  classical
  let ok (k n : ℕ) := ∃ s t : Finset ℕ, Disjoint s t ∧
    (∀ i ∈ f n, Based s (i.atStage k)) ∧ (∀ j ∈ g n, Based t (j.atStage k))
  obtain ⟨u,grow,l⟩ := finite_test_diagonal (l := along) (depth := id)
    (tendsto_id.mono_left refines) ok (fun n => sep b c d (f n) (g n) (x.2 n) (y.2 n))
  choose! s t z a e using (show ∀ k, ok k (u k) → ∃ s t : Finset ℕ, Disjoint s t ∧
    (∀ i ∈ f (u k), Based s (i.atStage k)) ∧ (∀ j ∈ g (u k), Based t (j.atStage k)) from
    fun _ r => r)
  refine ⟨s,t,l.mono z,?_,?_⟩
  · intro n i m
    filter_upwards [l,grow.eventually (eventually_ge_atTop n)] with k v w
    exact a k v i (x.1 w m)
  intro n j m
  filter_upwards [l,grow.eventually (eventually_ge_atTop n)] with k v w
  exact e k v j (y.1 w m)

#print axioms place_countably
end
end Graviterra.Passage
