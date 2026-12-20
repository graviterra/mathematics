import TetraStereo.Combinatorics.CopyLayoutOverlap

/-! # Moving arbitrary finite views by their coincidence pattern

Request one transfer per observed bit. Even for partially overlapping
views this yields a single permutation preserving the separate complement
relations, with no ambient embedding required from the caller.
-/
namespace Graviterra.CopyLayout
open SignedOrbit SignedSelection
noncomputable section

variable {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    (v w : ∀ i, A i ↪ ℕ)

theorem views (h : ∀ i j a b, v i a = v j b ↔ w i a = w j b) :
    ∃ g : Perm, (∀ i x a, g.val x (w i a) = x (v i a)) ∧
      ∀ i x y, outside (Finset.univ.map (v i)) x y ↔
        outside (Finset.univ.map (w i)) (g.val x) (g.val y) := by
  let s (p : Σ i, A i) : Finset ℕ := {v p.1 p.2}
  let e (p : Σ i, A i) := (Equiv.swap (v p.1 p.2) (w p.1 p.2)).toEmbedding
  have c : Compatible s e := by
    rintro ⟨i,a⟩ ⟨j,b⟩ r hr t ht
    obtain rfl := Finset.mem_singleton.mp hr
    obtain rfl := Finset.mem_singleton.mp ht
    simpa [e] using (h i j a b).symm
  obtain ⟨σ,g,k,_,_,hit⟩ := realize_overlap s e c
  have maps (i : ι) (a : A i) : σ (v i a) = w i a := by
    simpa [e] using k ⟨i,a⟩ (v i a) (Finset.mem_singleton_self _)
  obtain ⟨f,_,hf⟩ := localize (fun i => Finset.univ.map (v i))
    (fun _ => σ.toEmbedding) g.val.surjective (fun _ x r _ => hit x r)
  have sends (i : ι) := hf i _ (Finset.Subset.refl _)
  refine ⟨f,?_,?_⟩
  · intro i x a
    rw [← maps]
    exact Seed.plant_bit (sends i) x (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  · intro i x y
    have eq : (v i).trans σ.toEmbedding = w i := Function.Embedding.ext (maps i)
    simpa only [Finset.map_map,eq] using (sends i).rest x y

#print axioms views
end
end Graviterra.CopyLayout
