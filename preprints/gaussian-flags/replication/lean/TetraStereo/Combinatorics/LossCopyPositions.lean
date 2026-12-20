import TetraStereo.Combinatorics.LossReplication
import TetraStereo.Combinatorics.LossCoincidence

/-! # Prescribe the actual positions of every output block

No embedding of the ambient bit space is part of the input. A row can
overlap an old source block. Each family is internally disjoint.
-/
namespace Graviterra.LossGrid
open Fintype CubeAdapt Radix SignedSelection Passage AlphabetPlacement
noncomputable section

theorem extendPositions {J : Type} [Fintype J] (v w : J ↪ ℕ) :
    ∃ e : ℕ ↪ ℕ, v.trans e = w := by
  let s := fun i => ({v i} : Finset ℕ)
  let r := fun i => (Equiv.swap (v i) (w i)).toEmbedding
  have z : CopyLayout.Compatible s r := by
    intro i j a ha b hb
    obtain rfl := Finset.mem_singleton.mp ha
    obtain rfl := Finset.mem_singleton.mp hb
    simp [r]
  obtain ⟨σ,_,a,_⟩ := CopyLayout.realize_overlap s r z
  refine ⟨σ.toEmbedding, ?_⟩
  ext i
  exact (a i (v i) (Finset.mem_singleton_self _)).trans (Equiv.swap_apply_left _ _)

variable {S : SignedSelection.Rules} (h : Output S)
    {d : ℕ} {A : Fin d → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (c : Fin d → Clock)
    (v : ∀ i k, Fin ((c i).width k (card (A i))) ↪ ℕ)
    (q : Fin d → ℕ)
    (w : ∀ j : Index q, ∀ k, Fin ((c j.1).width k (card (A j.1))) ↪ ℕ)
    {ι : Type} (b : ι → Fin d)
    {P : ∀ i, ℝ → Setoid (A (b i))} (p : ∀ i, Path (P i))

theorem positioned (hd : 0 < d) (hq : ∀ j, 0 < q j)
    (input : ∀ k, Pairwise fun i j => Disjoint (Finset.univ.map (v i k)) (Finset.univ.map (v j k)))
    (output : ∀ k, Pairwise fun i j => Disjoint (Finset.univ.map (w i k)) (Finset.univ.map (w j k))) :
    Sample.AllTests (fun i => sample h (c (b i)) (v (b i)) (p i))
      (fun i => Sample.meanOf (fun j : Fin (q (b i)) =>
        sample h (c (b i)) (w ⟨b i,j⟩) (p i)) (List.ofFn id)) := by
  choose e a using fun k (j : Index q) => extendPositions (v j.1 k) (w j k)
  let s := fun k j => Finset.univ.map (v j k)
  have dis : ∀ k, Pairwise fun i j => Disjoint ((s k i.1).map (e k i))
      ((s k j.1).map (e k j)) := by
    intro k i j ne
    simp only [s,Finset.map_map,a]
    exact output k ne
  have r := replicate_ranks (A := fun i => A (b i)) h p (fun i => c (b i))
    (fun i => v (b i)) s input q hq e dis b hd (fun _ _ => Finset.Subset.refl _)
  have eq (i : ι) (j : Fin (q (b i))) :
      (fun k => (v (b i) k).trans (e k ⟨b i,j⟩)) = w ⟨b i,j⟩ :=
    funext fun k => a k ⟨b i,j⟩
  have same : copiesMean (A := fun i => A (b i)) h p (fun i => c (b i))
      (fun i => v (b i)) q e b = fun i => Sample.meanOf (fun j : Fin (q (b i)) =>
        sample h (c (b i)) (w ⟨b i,j⟩) (p i)) (List.ofFn id) := by
    funext i
    unfold copiesMean
    apply congrArg (fun f => Sample.meanOf f (List.ofFn id))
    funext j
    exact congrArg (fun pos => sample h (c (b i)) pos (p i)) (eq i j)
  rw [same] at r
  exact r

#print axioms extendPositions
#print axioms positioned
end
end Graviterra.LossGrid
