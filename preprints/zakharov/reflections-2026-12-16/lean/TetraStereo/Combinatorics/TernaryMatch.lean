import TetraStereo.Combinatorics.TernaryHall

/-! # Matching through trisections, including overlapping short intersections -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}
variable {p : ι → ι} {i j : ι} {S : Finset ι}

theorem Rooted.assign (hp : Rooted v p) (sameRoot : ∀ i j, old v i = old v j → p i = p j)
    (inj : Function.Injective v) (hu : UnitConfig v) (gv : ∀ i, good (v i))
    (cl : Steps v good pat) (cap : SmallBases v good pat) :
    ∃ w, Assigned v good pat p w := by
  let Kids := {i // p i ≠ i}
  obtain ⟨f,fi,fm⟩ := child_match hp inj gv hu cl cap
  choose pick goodp patp eqp using fun i : Kids => (mem_menu.mp (fm i)).2
  let w (i) := if h : p i = i then v i else pick ⟨i,h⟩
  have eq (i) (hi : p i = i) : w i = v i := dif_pos hi
  have neq (i) (hi : p i ≠ i) : w i = pick ⟨i,hi⟩ := dif_neg hi
  have spec (i) : good (w i) ∧ pat (w i) ⊆ pat (v i) ∩ pat (v (p i)) ∧
      (p i = i → w i = v i) ∧ (p i ≠ i → point 3 (w i) ∉ univ.image (old v)) := by
    by_cases hi : p i = i
    · simp [eq i hi,hi,gv]
    rw [neq i hi]
    exact ⟨goodp _,patp _,fun e => (hi e).elim,fun _ => by
      rw [eqp]
      exact (mem_menu.mp (fm _)).1⟩
  have chosen (i j : Kids) (e : point 3 (pick i) = point 3 (pick j)) : i.val = j.val := by
    rw [eqp,eqp] at e
    exact congrArg Subtype.val (fi e)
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

theorem match_small (inj : Function.Injective v) (hu : UnitConfig v) (gv : ∀ i, good (v i))
    (cl : Steps v good pat) (cap : SmallBases v good pat) :
    ∃ p w, Rooted v p ∧ Assigned v good pat p w := by
  obtain ⟨p,hp,same⟩ := roots v
  obtain ⟨w,hw⟩ := hp.assign same inj hu gv cl cap
  exact ⟨p,w,hp,hw⟩

assert_kernel_only Rooted.assign
assert_kernel_only match_small
#print axioms Zakharov.Lattice.Ternary.match_small
end Zakharov.Lattice.Ternary
