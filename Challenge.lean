module

public import Mathlib.Analysis.Convex.StdSimplex

public section

/-!
# Sharp common margin for pairwise exclusions

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The weight on a pair gives the maximum prohibited length minus one.
A word is a vector of natural multiplicities, allowing repeated probes.
The recursion on vertex ranks counts increasing paths including singletons.

The conclusion gives an optimal order, its explicit gain table and its
unit-score word. Normalizing that word attains the best simultaneous
margin. Against any competing table, a single distribution on vertices
certifies the bound for all probes at once. The integer conclusions
distinguish strict wins with row-constant positive gains from prescribed
absolute targets on arbitrary tables.
-/

namespace Graviterra.Delay
open scoped Classical
universe u

theorem graph_margin (I : Type u) [Fintype I] [Nonempty I]
    (q : I → I → ℕ) (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0) :
    let counts (f a : I → ℕ) :=
      ∀ i, a i = 1 + ∑ j, if f j < f i then q i j * a j else 0
    let legal (J : Type u) [Fintype J] (g : I → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let uniform (J : Type u) (g : I → J → ℝ) :=
      ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, 0 < g i j → g i j = c
    let simplex (J : Type u) [Fintype J] : Set (J → ℝ) :=
      { p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 }
    ∃ f a : I → ℕ, Function.Injective f ∧ counts f a ∧
      (∀ t b : I → ℕ, Function.Injective t → counts t b → (∑ i, a i) ≤ ∑ i, b i) ∧
      let P := ∑ i, a i
      let g₀ (i j : I) : ℝ := (if i = j then 1 else 0) -
        (if f j < f i then (q i j : ℝ) else 0)
      let p₀ (j : I) := (a j : ℝ) / (P : ℝ)
      0 < P ∧ legal I g₀ ∧ uniform I g₀ ∧
      (∀ i, ∑ j, g₀ i j * (a j : ℝ) = 1) ∧
      (∀ w : I → ℕ, (∀ i, 0 < ∑ j, g₀ i j * (w j : ℝ)) → ∀ i, a i ≤ w i) ∧
      p₀ ∈ simplex I ∧
      (∀ i, ∑ j, g₀ i j * p₀ j = 1 / (P : ℝ)) ∧
      ∀ (J : Type u) [Fintype J] (g : I → J → ℝ), legal J g →
        (∀ p ∈ simplex J, ∀ δ : ℝ,
          (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ 1 / (P : ℝ)) ∧
        (∃ π ∈ simplex I, ∀ j, (∑ i, π i * g i j) ≤ 1 / (P : ℝ)) ∧
        (uniform J g → ∀ w : J → ℕ,
          (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → P ≤ ∑ j, w j) ∧
        (∀ (w : J → ℕ) (t : ℕ),
          (∀ i, (t : ℝ) ≤ ∑ j, g i j * (w j : ℝ)) → t * P ≤ ∑ j, w j) := by
  sorry

end Graviterra.Delay
