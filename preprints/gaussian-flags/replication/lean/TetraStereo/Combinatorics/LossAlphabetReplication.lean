import TetraStereo.Combinatorics.LossCopyPositions
import TetraStereo.Combinatorics.SampleAssembly

/-! # Matrix replication on arbitrary finite alphabet blocks

The copies occupy any mutually disjoint output blocks of the specified
widths. Every copy may use a different alphabet permutation, which must
be shared by all the columns from that block. No common chain is required.
-/
namespace Graviterra.LossGrid
open Fintype CubeAdapt Radix SignedSelection Passage AlphabetPlacement GridMetric
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
    {d : ℕ} {A : Fin d → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (c : Fin d → Clock)
    (v : ∀ i k, Fin ((c i).width k (card (A i))) ↪ ℕ)
    (q : Fin d → ℕ)
    (w : ∀ j : Index q, ∀ k, Fin ((c j.1).width k (card (A j.1))) ↪ ℕ)
    {ι : Type} (b : ι → Fin d)
    {P : ∀ i, ℝ → Setoid (A (b i))} (p : ∀ i, Path (P i))

    (f : ∀ j : Index q, Equiv.Perm (A j.1))
    {Q : ∀ i, Fin (q (b i)) → ℝ → Setoid (A (b i))} (r : ∀ i j, Path (Q i j))

/-- A matrix test can contain any number of columns from each block.
The path at copy j must be the transported path for that column. -/
theorem alphabet_replication (hd : 0 < d) (hq : ∀ j, 0 < q j)
    (input : ∀ k, Pairwise fun i j => Disjoint (Finset.univ.map (v i k)) (Finset.univ.map (v j k)))
    (output : ∀ k, Pairwise fun i j => Disjoint (Finset.univ.map (w i k)) (Finset.univ.map (w j k)))
    (same : ∀ i j t x y, (P i t).r x y ↔
      (Q i j t).r (f ⟨b i,j⟩ x) (f ⟨b i,j⟩ y)) :
    Sample.AllTests (fun i => sample h (c (b i)) (v (b i)) (p i))
      (fun i => Sample.meanOf (fun j : Fin (q (b i)) =>
        sample h (c (b i)) (w ⟨b i,j⟩) (r i j)) (List.ofFn id)) := by
  refine (positioned h c v q w b p hd hq input output).trans ?_
  obtain ⟨σ,z⟩ := Sample.assemble h (fun k j => Finset.univ.map (w j k)) output
    (fun j => motion (c j.1) (w j) (f j)) (fun j => motion_scope _ _ _)
  apply Sample.action_tests σ
  intro i
  apply Sample.act_mean h σ
  intro j
  have located (k : ℕ) : Located h (Finset.univ.map (w ⟨b i,j⟩ k))
      ((sample h (c (b i)) (w ⟨b i,j⟩) (p i)).atStage k) :=
    ((Classical.choice (exists_code (p i))).package (c (b i)) (w ⟨b i,j⟩)).located h (fun _ => 1) k
  exact (z ⟨b i,j⟩ _ located).trans
    (move_path h (c (b i)) (w ⟨b i,j⟩) (f ⟨b i,j⟩) (p i) (r i j) (same i j))

#print axioms alphabet_replication
end
end Graviterra.LossGrid
