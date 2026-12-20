import TetraStereo.Combinatorics.CopyLayout

/-! # One permutation implementing independent block embeddings

The complement relation holds separately for each block, including for
every subblock. The target family may overlap the source family. Each
family must be internally disjoint. The same permutation works for every
threshold, sign and subblock simultaneously.
-/
namespace Graviterra.CopyLayout
open SignedOrbit SignedSelection AlphabetPlacement
noncomputable section

variable {ι : Type} [Fintype ι]
    (s : ι → Finset ℕ) (hs : Pairwise fun i j => Disjoint (s i) (s j))
    (e : ι → ℕ ↪ ℕ)
    (he : Pairwise fun i j => Disjoint ((s i).map (e i)) ((s j).map (e j)))

include hs he

theorem transfer_sends :
    ∃ g : Perm, ∀ j, Sends (Seed.plant (e j) (s j)) g :=
  simultaneousMoves hs he (fun j => Seed.plant (e j) (s j))

theorem transfer :
    ∃ g : Perm, (∀ j x i, i ∈ s j → g.val x (e j i) = x i) ∧
      ∀ j x y, outside (s j) x y ↔ outside ((s j).map (e j)) (g.val x) (g.val y) := by
  obtain ⟨g,hg⟩ := transfer_sends s hs e he
  exact ⟨g,fun j x _ hi => Seed.plant_bit (hg j) x hi,fun j => (hg j).rest⟩

theorem transfer_subblocks :
    ∃ g : Perm, ∀ j (b : Finset ℕ), b ⊆ s j →
      Sends (Seed.plant (e j) b) g ∧
        ∀ l, Supported b l → rename g l = Seed.embed (e j) l := by
  obtain ⟨g,hg⟩ := transfer_sends s hs e he
  refine ⟨g,fun j b hb => ?_⟩
  have a := Seed.plant_restrict (hg j) hb
  exact ⟨a,fun _ hl => (Seed.embed_eq hl a).symm⟩

#print axioms transfer_sends
#print axioms transfer
#print axioms transfer_subblocks
end
end Graviterra.CopyLayout
