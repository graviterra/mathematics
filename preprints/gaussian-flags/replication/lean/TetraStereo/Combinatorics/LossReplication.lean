import TetraStereo.Combinatorics.LossPlacement
import TetraStereo.Combinatorics.BlockCopies

/-! # Simultaneous replication by copies of the original paths

A column can use only part of its source block. Restricting the same
plant map to each such part preserves the complementary agreement
needed for negative signed readings.
-/
namespace Graviterra.GridMetric
open RankForcing.Table SignedSelection SignedOrbit
theorem Located.enlarge {S : Rules} {h : Output S} {s t : Finset ℕ}
    {A : Flag (termRank S)} (x : Located h s A) (sub : s ⊆ t) : Located h t A := by
  induction x with
  | zero => exact .zero
  | basic e => exact .basic (supported_mono sub e)
  | scaled _ pos ih => exact .scaled ih pos
  | add _ _ u v => exact .add u v
end Graviterra.GridMetric

namespace Graviterra.LossGrid
open CubeAdapt Fintype Radix GridMetric SignedSelection Passage AlphabetPlacement
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
    {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {P : ∀ i, ℝ → Setoid (A i)} (p : ∀ i, Path (P i)) (c : ι → Clock)
    (v : ∀ i k, Fin ((c i).width k (card (A i))) ↪ ℕ)

open Filter
variable {d : ℕ} (s : ℕ → Fin d → Finset ℕ)
    (hs : ∀ k, Pairwise fun i j => Disjoint (s k i) (s k j))
    (q : Fin d → ℕ) (hq : ∀ i, 0 < q i) (u : ℕ → Index q → ℕ ↪ ℕ)
    (hu : ∀ k, Pairwise fun i j => Disjoint ((s k i.1).map (u k i)) ((s k j.1).map (u k j)))
    (b : ι → Fin d)
local notation "Y" => Family.series (universeOf h)

def copyAt (i : ι) (j : Fin (q (b i))) :=
  sample h (c i) (fun k => (v i k).trans (u k ⟨b i,j⟩)) (p i)

def copiesMean (i : ι) :=
  Sample.meanOf (copyAt h p c v q u b i) (List.ofFn id)

theorem copies_read (i : ι) :
    (Y).reading (copiesMean h p c v q u b i) =
      Sample.normalized (realized (Y).target)
        (fun j => reading h (c i) (fun k => (v i k).trans (u k ⟨b i,j⟩)) (p i))
        (List.ofFn id) :=
  Sample.meanOf_read _ _

include hs hq hu in
theorem replicate_ranks (hd : 0 < d) (inside : ∀ i k, Finset.univ.map (v i k) ⊆ s k (b i)) :
    Sample.AllTests (records h p c v) (copiesMean h p c v q u b) := by
  have eq : Sample.repeated hd s hs q hq u hu b (records h p c v) = copiesMean h p c v q u b := by
    funext i
    apply Sample.repeated_mean hd s hs q hq u hu b (records h p c v) i (copyAt h p c v q u b i)
    intro j k
    exact planted h p c v i (fun l => u l ⟨b i,j⟩) k
      (Seed.plant_restrict (Seed.plant_exists (u k ⟨b i,j⟩) (s k (b i))).choose_spec
        (inside i k))
  rw [← eq]
  exact Sample.repeated_ranks hd s hs q hq u hu b _ fun i =>
    Eventually.of_forall fun k => (here h p c v i k).enlarge (inside i k)

include hs hq in
theorem fresh_copies (hd : 0 < d) (inside : ∀ i k, Finset.univ.map (v i k) ⊆ s k (b i)) :
    ∃ e : ℕ → Index q → ℕ ↪ ℕ,
      (∀ k, Pairwise fun i j => Disjoint ((s k i.1).map (e k i)) ((s k j.1).map (e k j))) ∧
      (∀ k a (j : Index q), Disjoint (s k a) ((s k j.1).map (e k j))) ∧
      Sample.AllTests (records h p c v) (copiesMean h p c v q e b) := by
  let e := fun k (i : Index q) => CopyLayout.row (s k) i.2.val
  have good := fun k => CopyLayout.row_fresh (s k) (hs k) q
  exact ⟨e,good,fun k a j => CopyLayout.row_free (s k) a j.1 j.2.val,
    replicate_ranks h p c v s hs q hq e good b hd inside⟩

#print axioms copies_read
#print axioms replicate_ranks
#print axioms fresh_copies
end
end Graviterra.LossGrid
