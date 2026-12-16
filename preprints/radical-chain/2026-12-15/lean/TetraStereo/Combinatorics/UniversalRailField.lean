import TetraStereo.Combinatorics.UniversalRailFieldFlip

/-! # Counting conjugates of a real radical expression

A family of distinct values obtained by independent prime square root
sign changes gives a lower bound for the rational algebraic degree.
-/
namespace TetraStereo.Combinatorics.Universal.Rail
open Polynomial

variable {ι α : Type} [Fintype ι] {p : ι → ℕ} {f : ι → Bool} {x y z w : ℝ}

theorem Conj.eq (h : Conj p f x y) (k : Conj p f z w)
    (hp : ∀ i, Nat.Prime (p i)) (inj : Function.Injective p) :
    x = z ↔ y = w := by
  simpa only [sub_eq_zero] using (h.sub k).eq_zero hp inj

theorem conjugate_bound [Fintype α] (hp : ∀ i, Nat.Prime (p i)) (inj : Function.Injective p)
    (u : α → ℝ) (one : Function.Injective u) (h : ∀ a, ∃ f, Conj p f x (u a)) :
    Fintype.card α ≤ (minpoly ℚ x).natDegree := by
  classical
  let M := (minpoly ℚ x).aroots ℝ
  have contain : Finset.univ.image u ⊆ M.toFinset := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨f,ha⟩ := h a
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨minpoly.ne_zero ha.integral,ha.minpoly hp inj⟩)
  rw [← Finset.card_univ,← Finset.card_image_of_injective _ one]
  exact (Finset.card_le_card contain).trans
    (M.toFinset_card_le.trans (card_roots_map_le_natDegree _))

assert_kernel_only Conj.eq
assert_kernel_only conjugate_bound
end TetraStereo.Combinatorics.Universal.Rail
