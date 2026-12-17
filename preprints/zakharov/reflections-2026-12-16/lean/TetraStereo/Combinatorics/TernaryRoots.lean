import TetraStereo.Combinatorics.TernaryPool

/-! # Enough fresh residues for all edges assigned to a minimal intersection -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}

def Rooted (v : ι → Pt) (p : ι → ι) : Prop :=
  ∀ i, p (p i) = p i ∧ old v (p i) = old v i

theorem roots (v : ι → Pt) : ∃ p, Rooted v p ∧ ∀ i j, old v i = old v j → p i = p j := by
  have ex (s : ↥(univ.image (old v))) : ∃ i, old v i = s.val := by
    obtain ⟨i,_,e⟩ := mem_image.mp s.property
    exact ⟨i,e⟩
  choose f hf using ex
  let t (i) : ↥(univ.image (old v)) := ⟨old v i,mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨fun i => f (t i),fun i => ⟨?_,hf (t i)⟩,fun i j e => congrArg f (show t i = t j from Subtype.ext e)⟩
  exact congrArg f (Subtype.ext (hf (t i)))

variable {p : ι → ι}

noncomputable def kids (v : ι → Pt) (pat : Pt → Finset α) (p : ι → ι) (C : Finset α) :=
  (labels v pat C).filter fun i => p i ≠ i ∧ p i ∈ labels v pat C

theorem Rooted.budget (hp : Rooted v p) (pat : Pt → Finset α) (C : Finset α) :
    (kids v pat p C).card + ((labels v pat C).image (old v)).card ≤
      (labels v pat C).card := by
  let W := labels v pat C
  let K := kids v pat p C
  have sub : K ⊆ W := filter_subset _ _
  have inc : W.image (old v) ⊆ (W \ K).image (old v) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    by_cases k : i ∈ K
    · have pk := (mem_filter.mp k).2.2
      refine mem_image.mpr ⟨p i,mem_sdiff.mpr ⟨pk,?_⟩,(hp i).2⟩
      exact fun bad => (mem_filter.mp bad).2.1 (hp i).1
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,k⟩)
  have b := (card_le_card inc).trans card_image_le
  have s := card_sdiff_add_card_eq_card sub
  change K.card + (W.image (old v)).card ≤ W.card
  omega

def LocalSupply (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α) : Prop :=
  ∀ C, Bottom good pat C →
    (labels v pat C).card ≤ (pool good pat C ∪ (labels v pat C).image (old v)).card

theorem Rooted.local_matching (hp : Rooted v p) (gv : ∀ i, good (v i))
    (hs : LocalSupply v good pat) (hc : Bottom good pat C) :
    ∃ w : ↥(kids v pat p C) → Pt, (∀ i, good (w i) ∧ pat (w i) = C ∧
      point 3 (w i) ∉ univ.image (old v)) ∧ Function.Injective (fun i => point 3 (w i)) := by
  have le := hp.budget pat C
  have size := hs C hc
  rw [←hc.available gv] at size
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(kids v pat p C) ≤ Fintype.card ↥(fresh v good pat C) by
      rw [Fintype.card_coe,Fintype.card_coe];omega)
  choose w hw using fun i => mem_pool.mp (mem_sdiff.mp (f i).property).1
  refine ⟨w,fun i => ⟨(hw i).1,(hw i).2.1,?_⟩,?_⟩
  · rw [(hw i).2.2]
    exact (mem_sdiff.mp (f i).property).2
  · intro i j e
    apply f.injective
    exact Subtype.ext (((hw i).2.2).symm.trans (e.trans (hw j).2.2))

assert_kernel_only roots
assert_kernel_only Rooted.budget
assert_kernel_only Rooted.local_matching
end Zakharov.Lattice.Ternary
