import TetraStereo.Combinatorics.TernaryPrivate

/-! # Realizing the reflection and routing hypotheses by matching -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B : Finset (Fin n)}
  {x y z w : Pt} {s : Finset (Fin n)}
variable {U : Finset (Finset (Fin n))} {q : ↥U → Pt} {p : ↥s → ↥s} {a : ↥s → Pt}
  {G : Finset (Fin n)}
attribute [local instance 2000] decSites

noncomputable def tag (b : Fin 5 → Row (Fin n)) (a : ↥s → Pt) (i : Fin n) : Res :=
  if h : i ∈ s then point 3 (a ⟨i,h⟩) else cloud 3 b i

theorem tag_at (b : Fin 5 → Row (Fin n)) (a : ↥s → Pt) (i : ↥s) :
    tag b a i.val = point 3 (a i) := dif_pos i.property

noncomputable def palette (a : ↥s → Pt) (q : ↥U → Pt) := univ.image (key a q)

noncomputable def decode (a : ↥s → Pt) (q : ↥U → Pt) : Res → Pt :=
  Function.extend (key a q) (owner a q) (fun _ => 0)

theorem decode_key (inj : Function.Injective (key a q)) (i : ↥s ⊕ ↥U) :
    decode a q (key a q i) = owner a q i := inj.extend_apply _ _ _

theorem palette_card (inj : Function.Injective (key a q)) :
    (palette a q).card = s.card + U.card := by
  rw [palette,card_image_of_injective _ inj,card_univ,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]

theorem at_private (ha : Assigned (chosen b s) (Eligible b s) (through b) p a)
    (hq : ∀ i, Lone b i.val (q i)) (inj : Function.Injective (key a q)) (f : ↥U) :
    TernaryAt b f.val (q f) (palette a q) (tag b a) (decode a q) := by
  refine ⟨(hq f).1,(hq f).2,mem_image.mpr ⟨.inr f,mem_univ _,rfl⟩,?_,?_⟩
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    rw [decode_key inj]
    refine ⟨rfl,?_⟩
    rcases i with i|i
    · exact (ha.2 i).1.1.rep
    · obtain ⟨A,hA,_⟩ := (hq i).1.private_support
      exact ⟨A,hA⟩
  intro r hr diff A rep sub
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  rw [decode_key inj] at rep
  rcases i with i|i
  · have m := (mem_through rep).mpr ⟨(hq f).1.peak,sub⟩
    have k := (mem_inter.mp ((ha.2 i).2.1 m)).1
    have l := ((mem_through (pair_vertex b i.val)).mp k).2
    exact mem_image.mpr ⟨i.val,singleton_subset_iff.mp l,tag_at b a i⟩
  · have k : f = i := Subtype.ext ((hq i).only rep (hq f).1.peak sub)
    subst i
    exact (diff rfl).elim

theorem actual_routes (hp : Rooted (chosen b s) p)
    (ha : Assigned (chosen b s) (Eligible b s) (through b) p a)
    (inj : Function.Injective (key a q)) (hf : Peak b F) (i : Fin n) :
    Routed3 b F (palette a q) (tag b a) (decode a q) i := by
  by_cases h : i ∈ s
  swap
  · exact .inl (dif_neg h)
  let k : ↥s := ⟨i,h⟩
  have eq : tag b a i = key a q (.inl k) := tag_at b a k
  refine .inr (.inl ⟨(p k).val,?_,?_⟩)
  · rw [tag_at b a (p k),(ha.2 (p k)).2.2.1 (hp k).1]
    exact (hp k).2
  intro A rep sub
  rw [eq,decode_key inj] at rep
  have m := (mem_through rep).mpr ⟨hf,sub⟩
  have l := (mem_inter.mp ((ha.2 k).2.1 m)).2
  exact singleton_subset_iff.mp ((mem_through (pair_vertex b (p k).val)).mp l).2

assert_kernel_only palette_card
assert_kernel_only at_private
assert_kernel_only actual_routes
end Zakharov.Lattice.Ternary
