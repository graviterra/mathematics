module

public import Mathlib.Order.Closure
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

public section

/-!
# Independent composition and least generators

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The first equivalence concerns a closure operator taking finite sets to finite
sets. The ground type may be infinite. A least generator must be contained in
every other generator of the same closed set.

For the second equivalence, take a finite ground type and require that the
empty set is closed. A finite set indexes a primitive probe. A word is a list
of such probes, with repetitions allowed. Each word scores one fixed
alternative throughout the list, multiplying the primitive scores. Its score
on the empty list is one. The same table realizes the closure using either
all words or just one-letter words. Membership in the closure means that
some member of the input family ties or beats the candidate on each test.
-/

namespace Replication

theorem antiExchange_iff_leastBases {X : Type*} [DecidableEq X]
    {c : ClosureOperator (Finset X)} :
    (∀ ⦃A : Finset X⦄ ⦃x y : X⦄, x ∉ c A → y ∉ c A →
      x ∈ c (insert y A) → y ∈ c (insert x A) → x = y) ↔
    ∀ D, c D = D → ∃ B, c B = D ∧ ∀ A, c A = D → B ⊆ A := by
  sorry

theorem independent_iff_antiExchange {X : Type*} [DecidableEq X] [Fintype X]
    {c : ClosureOperator (Finset X)} (h0 : c ∅ = ∅) :
    let s (f : Finset X → X → ℕ) (w : List (Finset X)) (x : X) : ℝ :=
      2 ^ (w.map (fun i => f i x)).sum
    (∃ f : Finset X → X → ℕ,
      (Nonempty (List (Finset X)) ∧
        (∀ w x, 0 ≤ s f w x) ∧
        (∀ u v, ∃ w, ∀ x, s f w x = s f u x * s f v x) ∧
        (∀ x y, (∀ w, s f w x = s f w y) → x = y)) ∧
      (∀ A x, x ∈ c A ↔ ∀ w, ∃ a ∈ A, s f w x ≤ s f w a) ∧
      (∀ A x, x ∈ c A ↔ ∀ i, ∃ a ∈ A, s f [i] x ≤ s f [i] a)) ↔
    (∀ ⦃A : Finset X⦄ ⦃x y : X⦄, x ∉ c A → y ∉ c A →
      x ∈ c (insert y A) → y ∈ c (insert x A) → x = y) := by
  sorry

end Replication
