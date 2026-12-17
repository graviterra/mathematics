import TetraStereo.Combinatorics.TernaryRoots

/-! # Global matching with a prescribed and retained root in each residue -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}
variable {p : ι → ι}

def Assigned (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α)
    (p : ι → ι) (w : ι → Pt) : Prop :=
  Function.Injective (fun i => point 3 (w i)) ∧ ∀ i, good (w i) ∧
    pat (w i) ⊆ pat (v i) ∩ pat (v (p i)) ∧
    (p i = i → w i = v i) ∧ (p i ≠ i → point 3 (w i) ∉ univ.image (old v))

theorem Rooted.matching (hp : Rooted v p) (sameRoot : ∀ i j, old v i = old v j → p i = p j)
    (inj : Function.Injective v)
    (gv : ∀ i, good (v i)) (hs : LocalSupply v good pat) :
    ∃ w, Assigned v good pat p w := by
  let Kids := {i // p i ≠ i}
  let Base := {C // Bottom good pat C}
  have ex (i : Kids) : ∃ R : Base, i.val ∈ kids v pat p R.val := by
    have hit : Hit good pat (pat (v i.val) ∩ pat (v (p i.val))) :=
      ⟨_,_,gv _,gv _,(inj.ne i.property).symm,(hp i.val).2.symm,rfl⟩
    obtain ⟨C,hc,sub⟩ := hit.minimal
    have cs := subset_inter_iff.mp sub
    exact ⟨⟨C,hc⟩,mem_filter.mpr ⟨mem_labels.mpr cs.1,i.property,mem_labels.mpr cs.2⟩⟩
  choose base kb using ex
  choose f prop fid using fun C : Base => hp.local_matching gv hs C.property
  let pick (i : Kids) := f (base i) ⟨i.val,kb i⟩
  have ok (i : Kids) : good (pick i) ∧ pat (pick i) = (base i).val ∧
      point 3 (pick i) ∉ univ.image (old v) := prop (base i) ⟨i.val,kb i⟩
  let w (i) := if h : p i = i then v i else pick ⟨i,h⟩
  have eq (i) (hi : p i = i) : w i = v i := dif_pos hi
  have neq (i) (hi : p i ≠ i) : w i = pick ⟨i,hi⟩ := dif_neg hi
  have spec (i) : good (w i) ∧ pat (w i) ⊆ pat (v i) ∩ pat (v (p i)) ∧
      (p i = i → w i = v i) ∧ (p i ≠ i → point 3 (w i) ∉ univ.image (old v)) := by
    by_cases hi : p i = i
    · simp [eq i hi,hi,gv]
    rw [neq i hi]
    obtain ⟨a,b,c⟩ := ok ⟨i,hi⟩
    obtain ⟨u,_,v'⟩ := mem_filter.mp (kb ⟨i,hi⟩)
    exact ⟨a,b.symm ▸ subset_inter (mem_labels.mp u) (mem_labels.mp v'),fun e => (hi e).elim,fun _ => c⟩
  have chosen (i j : Kids) (e : point 3 (pick i) = point 3 (pick j)) : i.val = j.val := by
    have tags : base i = base j := by
      refine Subtype.ext ((base i).property.agree (base j).property
        (mem_pool.mpr ⟨_,(ok i).1,(ok i).2.1,e⟩) (mem_pool.mpr ⟨_,(ok j).1,(ok j).2.1,rfl⟩))
    unfold pick at e
    have aux (R S : Base) (same : R = S) (x : ↥(kids v pat p R.val))
        (y : ↥(kids v pat p S.val)) (e' : point 3 (f R x) = point 3 (f S y)) :
        x.val = y.val := by
      subst S
      exact congrArg Subtype.val (fid R e')
    exact aux (base i) (base j) tags ⟨i.val,kb i⟩ ⟨j.val,kb j⟩ e
  refine ⟨w,?_,spec⟩
  intro i j e
  change point 3 (w i) = point 3 (w j) at e
  by_cases a : p i = i
  · rw [eq i a] at e
    by_cases c : p j = j
    · rw [eq j c] at e
      exact a.symm.trans ((sameRoot i j e).trans c)
    exact ((spec j).2.2.2 c (mem_image.mpr ⟨i,mem_univ _,e⟩)).elim
  by_cases c : p j = j
  · rw [eq j c] at e
    exact ((spec i).2.2.2 a (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)).elim
  rw [neq i a,neq j c] at e
  exact chosen ⟨i,a⟩ ⟨j,c⟩ e

theorem match_all (inj : Function.Injective v) (gv : ∀ i, good (v i))
    (hs : LocalSupply v good pat) : ∃ p w, Rooted v p ∧ Assigned v good pat p w := by
  obtain ⟨p,hp,same⟩ := roots v
  obtain ⟨w,hw⟩ := hp.matching same inj gv hs
  exact ⟨p,w,hp,hw⟩

assert_kernel_only Rooted.matching
assert_kernel_only match_all
#print axioms Zakharov.Lattice.Ternary.match_all
end Zakharov.Lattice.Ternary
