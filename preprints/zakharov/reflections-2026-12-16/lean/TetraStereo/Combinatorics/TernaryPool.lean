import TetraStereo.Combinatorics.TernaryRouting

/-! # Minimal intersections of colliding points

Choose a minimal realizable intersection below a prescribed collision.
Two distinct minimal intersections have disjoint residue pools, even
if the two sets of original labels overlap. No rank split is needed.
-/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
abbrev Pt := Fin 5 → ℤ
abbrev Res := Space 3 5
variable {α ι : Type} [Fintype α] [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}

def Hit (good : Pt → Prop) (pat : Pt → Finset α) (C : Finset α) : Prop :=
  ∃ x y, good x ∧ good y ∧ x ≠ y ∧ point 3 x = point 3 y ∧ pat x ∩ pat y = C

def Bottom (good : Pt → Prop) (pat : Pt → Finset α) (C : Finset α) : Prop :=
  Hit good pat C ∧ ∀ D, Hit good pat D → D ⊆ C → D = C

noncomputable def labels (v : ι → Pt) (pat : Pt → Finset α) (C : Finset α) :=
  univ.filter fun i => C ⊆ pat (v i)

noncomputable def pool (good : Pt → Prop) (pat : Pt → Finset α) (C : Finset α) :=
  (univ : Finset Res).filter fun r => ∃ x, good x ∧ pat x = C ∧ point 3 x = r

omit [Fintype α] in
@[simp] theorem mem_labels {i : ι} : i ∈ labels v pat C ↔ C ⊆ pat (v i) := by
  simp [labels]

omit [Fintype α] in
@[simp] theorem mem_pool {r : Res} :
    r ∈ pool good pat C ↔ ∃ x, good x ∧ pat x = C ∧ point 3 x = r := by
  simp [pool]

theorem Hit.minimal (h : Hit good pat D) : ∃ C, Bottom good pat C ∧ C ⊆ D := by
  let X := univ.filter (fun A => Hit good pat A ∧ A ⊆ D)
  have mem (A) : A ∈ X ↔ Hit good pat A ∧ A ⊆ D := by simp [X]
  obtain ⟨C,hC,least⟩ := exists_min_image X card ⟨D,(mem D).mpr ⟨h,Subset.rfl⟩⟩
  obtain ⟨hit,sub⟩ := (mem C).mp hC
  exact ⟨C,⟨hit,fun A ha ac =>
    eq_of_subset_of_card_le ac (least _ ((mem A).mpr ⟨ha,ac.trans sub⟩))⟩,sub⟩

omit [Fintype α] in
theorem Bottom.contains (h : Bottom good pat C) (g : good y)
    (r : point 3 y ∈ pool good pat C) : C ⊆ pat y := by
  obtain ⟨x,gx,e,eq⟩ := mem_pool.mp r
  by_cases ne : x = y
  · subst x;exact e.ge
  have hit : Hit good pat (C ∩ pat y) := ⟨x,y,gx,g,ne,eq,by rw [e]⟩
  exact (h.2 _ hit inter_subset_left) ▸ inter_subset_right

omit [Fintype α] in
theorem Bottom.agree (hc : Bottom good pat C) (hd : Bottom good pat D)
    {s : Res} (a : s ∈ pool good pat C) (b : s ∈ pool good pat D) : C = D := by
  obtain ⟨x,gx,ex,rfl⟩ := mem_pool.mp a
  obtain ⟨y,gy,ey,e⟩ := mem_pool.mp b
  exact Subset.antisymm (ey ▸ hc.contains gy (e.symm ▸ a)) (ex ▸ hd.contains gx b)

abbrev old (v : ι → Pt) (i : ι) := point 3 (v i)

noncomputable def fresh (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α)
    (C : Finset α) := pool good pat C \ univ.image (old v)

omit [Fintype α] in
theorem Bottom.available (h : Bottom good pat C) (gv : ∀ i, good (v i)) :
    (fresh v good pat C).card + ((labels v pat C).image (old v)).card =
    (pool good pat C ∪ (labels v pat C).image (old v)).card := by
  let O := (labels v pat C).image (old v)
  have e : fresh v good pat C = pool good pat C \ O := by
    ext s
    simp only [fresh,mem_sdiff,O]
    constructor
    · exact fun ⟨a,b⟩ => ⟨a,fun z => b (image_mono (old v) (subset_univ _) z)⟩
    · rintro ⟨a,b⟩
      refine ⟨a,?_⟩
      intro mem
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact b (mem_image_of_mem _ (mem_labels.mpr (h.contains (gv i) a)))
  rw [e]
  exact card_sdiff_add_card _ _

assert_kernel_only Hit.minimal
assert_kernel_only Bottom.contains
assert_kernel_only Bottom.agree
assert_kernel_only Bottom.available
end Zakharov.Lattice.Ternary
