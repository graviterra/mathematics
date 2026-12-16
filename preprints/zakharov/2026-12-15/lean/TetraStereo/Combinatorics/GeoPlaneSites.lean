import TetraStereo.Combinatorics.GeoPlaneBase

/-!
# Weights on the six sites of a double triangle
-/
namespace Zakharov.Family.Plane
open Finset
open scoped Classical
variable {n : ℕ} {x y : Fin n → ℤ}

def pop (x y : Fin n → ℤ) (a b : ℤ) :=
  (univ.filter fun i => x i = a ∧ y i = b).card

def SideCase (I : Fin n → Prop) [DecidablePred I] (z : Fin n → ℤ) :=
  let t (p : ℤ) := (univ.filter fun i => I i ∧ z i = p).card
  0 < t 1 ∧ (19 ≤ (univ.filter I).card ∨ t 1 = 9 ∨
    (n = 43 ∧ t 0 = 5 ∧ t 1 = 8 ∧ t 2 = 5))

private theorem pop_eq (x y : Fin n → ℤ) (a b : ℤ) :
    pop x y a b = ∑ i, if x i = a ∧ y i = b then 1 else 0 := by
  simp [pop,sum_boole]

theorem Triangle.total (h : Triangle x y) :
    pop x y 0 0 + pop x y 2 0 + pop x y 0 2 +
    pop x y 1 1 + pop x y 0 1 + pop x y 1 0 = n := by
  simp only [pop_eq,← sum_add_distrib]
  have hc : (∑ _ : Fin n, (1:ℕ)) = n := by simp
  refine Eq.trans ?_ hc
  apply sum_congr rfl
  intro i _
  have ht := h.1 i
  have he : (x i = 0 ∧ y i = 0) ∨ (x i = 2 ∧ y i = 0) ∨ (x i = 0 ∧ y i = 2) ∨
      (x i = 1 ∧ y i = 1) ∨ (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0) := by omega
  rcases he with h|h|h|h|h|h <;> norm_num [h.1,h.2]

theorem side_total {I : Fin n → Prop} [DecidablePred I] {a b c d e f : ℤ}
    (h : ∀ i, I i ↔ (x i = a ∧ y i = b) ∨ (x i = c ∧ y i = d) ∨ (x i = e ∧ y i = f))
    (hne : (a ≠ c ∨ b ≠ d) ∧ (a ≠ e ∨ b ≠ f) ∧ (c ≠ e ∨ d ≠ f)) :
    pop x y a b + pop x y c d + pop x y e f = (univ.filter I).card := by
  simp only [pop_eq,← sum_add_distrib]
  have hc : ∑ i, (if I i then 1 else 0 : ℕ) = (univ.filter I).card := by simp
  refine Eq.trans ?_ hc
  apply sum_congr rfl
  intro i _
  simp only [h i]
  split_ifs <;> omega

theorem side_case {I : Fin n → Prop} [DecidablePred I] {z : Fin n → ℤ}
    {a b c d e f : ℤ}
    (mass : pop x y a b + pop x y c d + pop x y e f = (univ.filter I).card)
    (h0 : ∀ i, I i ∧ z i = 0 ↔ x i = a ∧ y i = b)
    (h2 : ∀ i, I i ∧ z i = 2 ↔ x i = c ∧ y i = d)
    (h1 : ∀ i, I i ∧ z i = 1 ↔ x i = e ∧ y i = f)
    (pos : 0 < pop x y e f)
    (cases : 19 ≤ pop x y a b + pop x y c d + pop x y e f ∨ pop x y e f = 9 ∨
      (n = 43 ∧ pop x y a b = 5 ∧ pop x y e f = 8 ∧ pop x y c d = 5)) :
    SideCase I z := by
  have key (p a b : ℤ) (hp : ∀ i, I i ∧ z i = p ↔ x i = a ∧ y i = b) :
      (univ.filter fun i => I i ∧ z i = p).card = pop x y a b :=
    congrArg Finset.card (filter_congr (fun i _ => hp i))
  unfold SideCase
  dsimp only
  rw [key _ _ _ h1,key _ _ _ h0,key _ _ _ h2,← mass]
  exact ⟨pos,cases⟩

assert_kernel_only Triangle.total
assert_kernel_only side_total
assert_kernel_only side_case
end Zakharov.Family.Plane
