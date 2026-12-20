import TetraStereo.Combinatorics.SeedEmbeddingDiagonal

/-! Primitive coordinates, composition and disjoint supports of the
row action. No assumption that the embedding is surjective. -/
namespace Graviterra.Seed
open SignedOrbit SignedSelection AlphabetPlacement
noncomputable section
variable {s t : Finset ℕ} {e : ℕ ↪ ℕ} {g : Perm}

@[simp] theorem embed_mark (e : ℕ ↪ ℕ) (i : ℕ) (b : Bool) (p : ℚ) :
    embed e (mark i b p) = mark (e i) b p := by
  obtain ⟨g,hg⟩ := plant_exists e {i}
  rw [embed_eq (mark_supported (Finset.mem_singleton_self i) b p) hg]
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  obtain ⟨x,rfl⟩ := g.val.surjective x
  obtain ⟨y,rfl⟩ := g.val.surjective y
  rw [rename_rel]
  cases b
  · have z := hg.rest x y
    simp only [Finset.map_singleton,outside,Finset.mem_singleton] at z
    exact z
  · change x i = y i ↔ g.val x (e i) = g.val y (e i)
    rw [plant_bit hg _ (Finset.mem_singleton_self _),plant_bit hg _ (Finset.mem_singleton_self _)]

theorem embed_injective (e : ℕ ↪ ℕ) : Function.Injective (embed e) := by
  intro a b h
  obtain ⟨s,hs⟩ := supported_exists a
  obtain ⟨t,ht⟩ := supported_exists b
  obtain ⟨g,hg⟩ := plant_exists e (s ∪ t)
  rw [embed_eq (supported_mono Finset.subset_union_left hs) hg,
    embed_eq (supported_mono Finset.subset_union_right ht) hg] at h
  exact (rename g).injective h

theorem plant_of_bits (first : ∀ x, ∀ i ∈ s, g.val x (e i) = x i)
    (second : ∀ x y, outside s x y ↔ outside (s.map e) (g.val x) (g.val y)) :
    Sends (plant e s) g where
  visible x := by
    funext j
    obtain ⟨k,rfl⟩ := (positions e s).surjective j
    rw [plant_apply]
    exact first x k k.property
  rest := second

@[simp] theorem embed_refl (l : Label) : embed (Function.Embedding.refl ℕ) l = l := by
  obtain ⟨s,h⟩ := supported_exists l
  have u : Sends (plant (Function.Embedding.refl ℕ) s) 1 :=
    plant_of_bits (fun _ _ _ => rfl) (fun _ _ => by rw [Finset.map_refl]; exact Iff.rfl)
  rw [embed_eq h u,rename_one]
  rfl

theorem embed_trans (e f : ℕ ↪ ℕ) (l : Label) :
    embed (e.trans f) l = embed f (embed e l) := by
  obtain ⟨s,h⟩ := supported_exists l
  obtain ⟨g,hg⟩ := plant_exists e s
  obtain ⟨k,hk⟩ := plant_exists f (s.map e)
  have u : Sends (plant (e.trans f) s) (k*g) := by
    apply plant_of_bits
    · intro x i hi
      change k.val (g.val x) (f (e i)) = x i
      exact (plant_bit hk _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩)).trans (plant_bit hg x hi)
    · intro x y
      rw [← Finset.map_map]
      exact (hg.rest _ _).trans (hk.rest _ _)
  rw [embed_eq h u,embed_eq (embed_supported e h) hk,embed_eq h hg,rename_mul]
  rfl

theorem inRows_disjoint (m n : ℕ) (h : Disjoint s t) :
    Disjoint (inRows m s) (inRows n t) := by
  refine Finset.disjoint_left.mpr fun r a b => ?_
  obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective r
  exact Finset.disjoint_left.mp h ((memRows s m i j).mp a).2 ((memRows t n i j).mp b).2

theorem embed_inRows {m i : ℕ} (hi : i < m) {l : Label} (h : Supported s l) :
    Supported (inRows m s) (embed (slot i) l) :=
  supported_mono (Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr hi))
    (embed_supported _ h)

#print axioms embed_mark
#print axioms embed_injective
#print axioms embed_refl
#print axioms embed_trans
#print axioms inRows_disjoint
#print axioms embed_inRows
end
end Graviterra.Seed
