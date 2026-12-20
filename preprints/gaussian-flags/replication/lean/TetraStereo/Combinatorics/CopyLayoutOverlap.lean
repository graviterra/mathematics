import TetraStereo.Combinatorics.CopyLayoutTransfer
import TetraStereo.Combinatorics.AlphabetRectangle
import TetraStereo.Combinatorics.SeedEmbeddingLaws

/-! # Exact compatibility of partially overlapping copies

Blocks may overlap, nest or repeat. Every coincidence of input indices
must be a coincidence of output indices, and conversely. This local test
is sufficient even for a single ambient coordinate permutation supported
on the union of all input and output bits. It is necessary even for a
surjective, possibly nonlinear transformation of the bit strings.
-/
namespace Graviterra.CopyLayout
open SignedOrbit SignedSelection AlphabetPlacement
noncomputable section

variable {ι : Type} (s : ι → Finset ℕ) (e : ι → ℕ ↪ ℕ)

/-- The supported parts of the maps glue to a partial injection. -/
def Compatible : Prop :=
  ∀ i j, ∀ a ∈ s i, ∀ b ∈ s j, e i a = e j b ↔ a = b

private theorem detect (a b : ℕ) (h : ∀ x : World, x a = x b) : a = b := by
  symm
  simpa using (h (fun k => decide (k = a))).symm

theorem necessary {g : World → World} (hg : Function.Surjective g)
    (h : ∀ j x i, i ∈ s j → g x (e j i) = x i) :
    Compatible s e := by
  intro i j a ha b hb
  constructor
  · intro eq
    apply detect
    intro x
    rw [← h i x a ha,← h j x b hb,eq]
  · intro eq
    apply detect
    intro x
    obtain ⟨y,rfl⟩ := hg x
    rw [h i y a ha,h j y b hb,eq]

variable [Fintype ι]

def footprint : Finset ℕ :=
  Finset.univ.biUnion s ∪ Finset.univ.biUnion (fun j => (s j).map (e j))

/-- The single common coordinate permutation can fix every unused index. -/
theorem extend_indices (h : Compatible s e) :
    ∃ f : Equiv.Perm ↥(footprint s e), ∀ j i, ∀ hi : i ∈ s j,
      (f ⟨i,Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_univ _,hi⟩)⟩).val = e j i := by
  let a := Finset.univ.biUnion s
  let b := footprint s e
  have own : ∀ i : ↥a, ∃ j, i.val ∈ s j := by
    intro i
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp i.property
    exact ⟨j,hj⟩
  choose k hk using own
  let u : ↥a ↪ ↥b :=
    ⟨fun i => ⟨i.val,Finset.mem_union_left _ i.property⟩,
      fun _ _ z => Subtype.ext (congrArg (fun r : ↥b => r.val) z)⟩
  let v : ↥a ↪ ↥b :=
    ⟨fun i => ⟨e (k i) i.val,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k i,Finset.mem_univ _,Finset.mem_map.mpr ⟨i.val,hk i,rfl⟩⟩)⟩,
      fun i j z => Subtype.ext ((h _ _ _ (hk i) _ (hk j)).mp (congrArg (fun r : ↥b => r.val) z))⟩
  obtain ⟨f,hf⟩ := Alphabet.Rectangle.extend rfl u v
  refine ⟨f,fun j i hi => ?_⟩
  let p : ↥a := ⟨i,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩⟩
  exact (congrArg Subtype.val (hf p)).trans ((h _ _ _ (hk p) _ hi).mpr rfl)

/-- The lift uses only the common footprint, even when blocks intersect. -/
theorem realize_overlap (h : Compatible s e) :
    ∃ (σ : Equiv.Perm ℕ) (g : Perm),
      (∀ j i, i ∈ s j → σ i = e j i) ∧
      (∀ i, i ∉ footprint s e → σ i = i) ∧
      Within (footprint s e) g.val ∧ (∀ x i, g.val x (σ i) = x i) := by
  obtain ⟨f,hf⟩ := extend_indices s e h
  let t := footprint s e
  let r : ↥t ≃ {i : ℕ // i ∈ t} := Equiv.refl _
  let σ := f.extendDomain r
  let g := lift t (Equiv.arrowCongr f (Equiv.refl Bool))
  have on_t (i : ℕ) (hi : i ∈ t) : σ i = (f ⟨i,hi⟩).val :=
    f.extendDomain_apply_subtype r hi
  have off_t (i : ℕ) (hi : i ∉ t) : σ i = i := f.extendDomain_apply_not_subtype r hi
  have local_g : Within t g.val := lift_within _
  refine ⟨σ,g,?_,off_t,local_g,?_⟩
  · intro j i hi
    exact (on_t i (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩))).trans (hf j i hi)
  · intro x i
    by_cases hi : i ∈ t
    · rw [on_t i hi]
      have eq : restrict t (g.val x) =
          Equiv.arrowCongr f (Equiv.refl Bool) (restrict t x) :=
        restrict_splice _ _
      have z := congrFun eq (f ⟨i,hi⟩)
      simp only [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.symm_apply_apply] at z
      exact z
    · rw [off_t i hi]
      exact local_g.1.outside _ _ hi

omit [Fintype ι] in
private theorem plant_of_perm {σ : Equiv.Perm ℕ} {g : Perm}
    (a : ∀ j i, i ∈ s j → σ i = e j i) (b : ∀ x i, g.val x (σ i) = x i)
    (j : ι) : Sends (Seed.plant (e j) (s j)) g := by
  have mem (i : ℕ) : σ i ∈ (s j).map (e j) ↔ i ∈ s j := by
    constructor
    · intro z
      obtain ⟨k,hk,eq⟩ := Finset.mem_map.mp z
      exact σ.injective ((a j k hk).trans eq) ▸ hk
    · intro hi
      exact Finset.mem_map.mpr ⟨i,hi,(a j i hi).symm⟩
  apply Seed.plant_of_bits
  · intro x i hi
    rw [← a j i hi,b]
  · intro x y
    constructor
    · intro z k
      obtain ⟨i,rfl⟩ := σ.surjective k
      rw [mem,b,b]
      exact z i
    · intro z i hi
      have eq := z _ (mt (mem i).mp hi)
      rwa [b,b] at eq

/-- A local realization can leave all unused bits fixed pointwise. -/
theorem local_overlap (h : Compatible s e) :
    ∃ g : Perm, Within (footprint s e) g.val ∧
      ∀ j, Sends (Seed.plant (e j) (s j)) g := by
  obtain ⟨_,g,a,_,w,b⟩ := realize_overlap s e h
  exact ⟨g,w,plant_of_perm s e a b⟩

theorem overlap_iff :
    (∃ g : Perm, ∀ j, Sends (Seed.plant (e j) (s j)) g) ↔ Compatible s e := by
  constructor
  · rintro ⟨g,hg⟩
    exact necessary s e g.val.surjective fun j x _ hi => Seed.plant_bit (hg j) x hi
  · intro h
    obtain ⟨g,_,b⟩ := local_overlap s e h
    exact ⟨g,b⟩

/-- If a surjection can implement the visible bits, a local one
can also preserve all complement relations, including on subblocks. -/
theorem localize {p : World → World} (hp : Function.Surjective p)
    (h : ∀ j x i, i ∈ s j → p x (e j i) = x i) :
    ∃ g : Perm, Within (footprint s e) g.val ∧
      ∀ j (b : Finset ℕ), b ⊆ s j → Sends (Seed.plant (e j) b) g := by
  obtain ⟨g,w,hg⟩ := local_overlap s e (necessary s e hp h)
  exact ⟨g,w,fun j _ hb => Seed.plant_restrict (hg j) hb⟩

#print axioms necessary
#print axioms extend_indices
#print axioms realize_overlap
#print axioms local_overlap
#print axioms overlap_iff
#print axioms localize
end
end Graviterra.CopyLayout
