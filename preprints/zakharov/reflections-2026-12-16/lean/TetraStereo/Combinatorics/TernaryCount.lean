import TetraStereo.Combinatorics.TernaryCenter

/-! # Counting the reflected endpoints forced by a palette of residues -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B Q : Finset (Fin n)}
  {x y q z : Fin 5 → ℤ}
  {P : Finset (Space 3 5)} {r : Space 3 5}

noncomputable def forced3 (q : Fin 5 → ℤ) (P : Finset (Space 3 5)) :=
  (P ∩ P.image (turn3 q)).erase (point 3 q)

theorem mem_forced3 : r ∈ forced3 q P ↔
    r ≠ point 3 q ∧ r ∈ P ∧ turn3 q r ∈ P := by
  rw [forced3,mem_erase,mem_inter]
  have h : r ∈ P.image (turn3 q) ↔ turn3 q r ∈ P := by
    constructor
    · intro hr
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
      rwa [turn3_twice q v]
    · intro hr
      exact mem_image.mpr ⟨_,hr,turn3_twice q r⟩
  rw [h]

theorem forced3_bound (q : Fin 5 → ℤ) (P : Finset (Space 3 5)) :
    2 * P.card ≤ 244 + (forced3 q P).card := by
  have u : (P ∪ P.image (turn3 q)).card ≤ 243 := by
    have := card_le_univ (P ∪ P.image (turn3 q))
    simpa only [Space,Fintype.card_fun,Fintype.card_fin,ZMod.card] using this
  have h := card_union_add_card_inter P (P.image (turn3 q))
  rw [card_image_of_injective _ (turn3_twice q).injective] at h
  unfold forced3
  by_cases hx : point 3 q ∈ P ∩ P.image (turn3 q)
  · have := card_erase_add_one hx
    omega
  · rw [erase_eq_of_notMem hx]
    omega

theorem forced3_isolated (hq : Site b F q) (one : ∀ z, Site b F z → z = q)
    (read : Space 3 5 → Fin 5 → ℤ)
    (ok : ∀ s ∈ P, point 3 (read s) = s ∧ ∃ A, Represents b A (read s))
    (hr : r ∈ forced3 q P) (ha : Represents b A x) (eq : point 3 x = r) :
    A ⊆ F ∧ x = read r := by
  obtain ⟨_,rP,tP⟩ := mem_forced3.mp hr
  obtain ⟨h1,C,hC⟩ := ok r rP
  obtain ⟨h2,D,hD⟩ := ok _ tP
  obtain ⟨af,_,sx⟩ := ternary_reflection hq one ha hD (by rw [eq,h2])
  obtain ⟨_,_,sy⟩ := ternary_reflection hq one hC hD (by rw [h1,h2])
  exact ⟨af,funext fun l => by have := sx l; have := sy l; omega⟩

assert_kernel_only mem_forced3
assert_kernel_only forced3_bound
assert_kernel_only forced3_isolated
#print axioms Zakharov.Lattice.forced3_bound
end Zakharov.Lattice
