import TetraStereo.Combinatorics.LossReroute
import TetraStereo.Combinatorics.CopyLayoutTransfer
import TetraStereo.Combinatorics.SampleDiagram
import TetraStereo.Combinatorics.SampleAction

/-! # Rank invariance under simultaneous changes of bit positions

The columns may have different alphabets and clocks. In a single block,
their bit placements may overlap in any way, including strict containment.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype Radix GridMetric SignedSelection Passage AlphabetPlacement
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
    {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {P : ∀ i, ℝ → Setoid (A i)} (p : ∀ i, Path (P i)) (c : ι → Clock)
    (v : ∀ i k, Fin ((c i).width k (card (A i))) ↪ ℕ)

def records (i : ι) := sample h (c i) (v i) (p i)

theorem planted (i : ι) (e : ℕ → ℕ ↪ ℕ) (k : ℕ) {g : SignedOrbit.Perm}
    (a : Sends (Seed.plant (e k) (Finset.univ.map (v i k))) g) :
    relabel h g ((records h p c v i).atStage k) =
      (sample h (c i) (fun t => (v i t).trans (e t)) (p i)).atStage k := by
  apply reroute
  · exact fun x j => Seed.plant_bit a x (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  simpa only [Finset.map_map] using a.rest

theorem here (i : ι) (k : ℕ) :
    Located h (Finset.univ.map (v i k)) ((records h p c v i).atStage k) :=
  ((Classical.choice (exists_code (p i))).package (c i) (v i)).located h (fun _ => 1) k

variable {J : Type} [Fintype J] (s : ℕ → J → Finset ℕ)
    (hs : ∀ k, Pairwise fun i j => Disjoint (s k i) (s k j))
    (e : ℕ → J → ℕ ↪ ℕ)
    (he : ∀ k, Pairwise fun i j => Disjoint ((s k i).map (e k i)) ((s k j).map (e k j)))
    (b : ι → J)

include hs he in
theorem placement_ranks (inside : ∀ i k, Finset.univ.map (v i k) ⊆ s k (b i)) :
    Sample.SameRanks (records h p c v)
      (records h p c (fun i k => (v i k).trans (e k (b i)))) := by
  choose g w using fun k => CopyLayout.transfer_sends (s k) (hs k) (e k) (he k)
  apply Sample.from_action (Sample.action h g)
  intro i
  rw [Sample.action_read]
  apply congrArg
  apply Sample.stage_ext h
  intro k
  exact planted h p c v i (fun l => e l (b i)) k (Seed.plant_restrict (w k (b i)) (inside i k))

#print axioms planted
#print axioms here
#print axioms placement_ranks
end
end Graviterra.LossGrid
