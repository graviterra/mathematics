import TetraStereo.Combinatorics.SampleExpressions
import TetraStereo.Combinatorics.SampleMean
import TetraStereo.Combinatorics.CopyLayout
import TetraStereo.Combinatorics.GridLocated

/-! # A simultaneous copy plan for a block diagram

Use any positive copy count per source block and any disjoint placements
of the outputs. The supports and maps may change at every stage.
Columns in one block can overlap.
-/
namespace Graviterra.Passage.Sample
open Filter GridMetric RankForcing SignedSelection AlphabetPlacement
noncomputable section
variable {S : SignedSelection.Rules} {h : Output S}
    {ι : Type} {d : ℕ} (hd : 0 < d) (s : ℕ → Fin d → Finset ℕ)
    (hs : ∀ k, Pairwise fun i j => Disjoint (s k i) (s k j))
    (q : Fin d → ℕ) (hq : ∀ i, 0 < q i) (u : ℕ → Index q → ℕ ↪ ℕ)
    (hu : ∀ k, Pairwise fun i j => Disjoint ((s k i.1).map (u k i)) ((s k j.1).map (u k j)))
    (b : ι → Fin d) (f : ι → Sample h)

def layout (k : ℕ) := CopyLayout.place hd (s k) (hs k) q hq (u k) (hu k)

local notation "planK" => layout hd s hs q hq u hu

def repeated (i : ι) : Sample h :=
  replicate (planK) (fun _ => b i) (q := q (b i)) (fun _ => rfl) (f i)

theorem repeated_ranks
    (a : ∀ i, ∀ᶠ k in along, Located h (s k (b i)) ((f i).atStage k)) :
    AllTests f (repeated hd s hs q hq u hu b f) := by
  apply copy_tests (P := planK)
  intro i
  filter_upwards [a i] with k x
  rw [repeated,replicate_stage]
  exact (x.form ((planK) k) (b i) (Finset.Subset.refl _)
    (CopyLayout.place_routes hd (s k) (hs k) q hq (u k) (hu k) (b i))).whole.paired

/-- The concrete output is the normalized sum over the requested positions. -/
theorem repeated_mean (i : ι) (g : Fin (q (b i)) → Sample h)
    (e : ∀ j k, relabel h (((planK) k).send ⟨b i,j⟩) ((f i).atStage k) = (g j).atStage k) :
    repeated hd s hs q hq u hu b f i = meanOf g (List.ofFn id) := by
  apply stage_ext h
  intro k
  rw [repeated,replicate_stage,wholeMean,meanOf_stage]
  exact congrArg (fun z => GridMetric.mean z (List.ofFn id)) (funext fun j => e j k)

#print axioms repeated_ranks
#print axioms repeated_mean
end
end Graviterra.Passage.Sample
