import TetraStereo.Combinatorics.TernarySaturation

/-! # Twelve disjoint reflected pairs from the excess over half the occupied positions -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B Q : Finset (Fin n)}
  {x y q z : Fin 5 → ℤ}
  {P : Finset (Space 3 5)} {r : Space 3 5}

theorem turn3_self (q : Fin 5 → ℤ) : turn3 q (point 3 q) = point 3 q := by
  have f : ∀ a : ZMod 3, -a - a = a := by decide
  exact funext fun i => f _

theorem turn3_fixed (e : turn3 q r = r) : r = point 3 q := by
  funext i
  have f : ∀ a b : ZMod 3, -a - b = b → b = a := by decide
  exact f _ _ (congrFun e i)

theorem turn3_mem (h : r ∈ forced3 q P) : turn3 q r ∈ forced3 q P := by
  obtain ⟨ne,i,j⟩ := mem_forced3.mp h
  refine mem_forced3.mpr ⟨?_,j,by rwa [turn3_twice q r]⟩
  exact fun e => ne ((turn3_twice q).injective (e.trans (turn3_self q).symm))

theorem twelve_pairs
    {V : Finset (Space 3 5)} (sub : V ⊆ forced3 q P) (big : (forced3 q P).card + 23 ≤ 2 * V.card) :
    ∃ L : Finset (Space 3 5), L.card = 12 ∧ L ⊆ V ∧ L.image (turn3 q) ⊆ V ∧
      ∀ r ∈ L, ∀ s ∈ L, r ≠ turn3 q s := by
  let e := Fintype.equivFin (Space 3 5)
  let W := V ∩ V.image (turn3 q)
  have inside (s) : s ∈ W ↔ s ∈ V ∧ turn3 q s ∈ V := by
    rw [show W = _ from rfl,mem_inter]
    constructor
    · rintro ⟨v,h⟩
      obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      exact ⟨v,by rwa [turn3_twice q r]⟩
    · rintro ⟨v,h⟩
      exact ⟨v,mem_image.mpr ⟨_,h,turn3_twice q s⟩⟩
  have large : 23 ≤ W.card := by
    have u : V ∪ V.image (turn3 q) ⊆ forced3 q P := by
      apply union_subset sub
      intro s hs
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
      exact turn3_mem (sub hr)
    have bnd := card_le_card u
    have h := card_union_add_card_inter V (V.image (turn3 q))
    rw [card_image_of_injective _ (turn3_twice q).injective] at h
    unfold W
    omega
  let D := W.filter (fun r => e r < e (turn3 q r))
  have cover : W ⊆ D ∪ D.image (turn3 q) := by
    intro s hs
    obtain ⟨v,w⟩ := (inside s).mp hs
    have ne : e s ≠ e (turn3 q s) := fun eq =>
      (mem_forced3.mp (sub v)).1 (turn3_fixed (e.injective eq.symm))
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,lt⟩)
    have t : turn3 q s ∈ W := (inside _).mpr ⟨w,by rwa [turn3_twice q s]⟩
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr
      ⟨t,by rwa [turn3_twice q s]⟩,turn3_twice q s⟩)
  have le := (card_le_card cover).trans (card_union_le _ _)
  rw [card_image_of_injective _ (turn3_twice q).injective] at le
  obtain ⟨L,inc,num⟩ := exists_subset_card_eq (show 12 ≤ D.card by omega)
  refine ⟨L,num,fun s hs => ((inside s).mp (mem_filter.mp (inc hs)).1).1,?_,?_⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    exact ((inside _).mp (mem_filter.mp (inc hr)).1).2
  · rintro _ hi j hj rfl
    have a := (mem_filter.mp (inc hi)).2
    rw [turn3_twice q j] at a
    exact (not_lt_of_ge a.le) (mem_filter.mp (inc hj)).2

assert_kernel_only turn3_self
assert_kernel_only turn3_fixed
assert_kernel_only turn3_mem
assert_kernel_only twelve_pairs
end Zakharov.Lattice
