module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

public section

/-!
# Graviterra · Projected specialization

The algebraic estimate in Section 4 of *Scalar exchange in the
seven-reading Gaussian geometry* works over an arbitrary field.
The domain X incorporates the fixed constraints. At scalar a,
only the B-image of the solutions of A x = a • J x is observed.

The ranks r, u, w take real values and are needed only on the
indicated subspaces. The set of distinguished domains is described
by good. If the same observed rank as at b occurs on an infinite
injective sequence, the sum of absolute deviations on every finite
set costs at most the rank of the input map J. Equality holds for
the fixed-space test A = J when B has the same kernel as J, b differs
from one and the sample contains one.
-/

namespace Graviterra.Exchange

theorem projected_specialization
    {K X Y Z : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    (A J : X →ₗ[K] Y) (B : X →ₗ[K] Z)
    (r : Submodule K X → ℝ) (u : Submodule K Y → ℝ) (w : Submodule K Z → ℝ)
    (good : Submodule K X → Prop)
    (mr : Monotone r) (mu : Monotone u) (zero : u ⊥ = 0)
    (bot : good ⊥) (top : good ⊤)
    (add : ∀ {S T}, good S → good T → good (S ⊔ T))
    (cut : ∀ {S}, good S → ∀ a : K, good (S ⊓ LinearMap.ker (A - a • J)))
    (nullity : ∀ {S}, good S → ∀ a : K,
      r S = r (S ⊓ LinearMap.ker (A - a • J)) + u (S.map (A - a • J)))
    (out : ∀ {S}, good S → r S = r (S ⊓ LinearMap.ker B) + w (S.map B))
    (hidden : good (LinearMap.ker B))
    (b : K) (f : ℕ → K) (inj : Function.Injective f)
    (same : ∀ i, w ((LinearMap.ker (A - f i • J)).map B) =
      w ((LinearMap.ker (A - b • J)).map B))
    (s : Finset K) :
    let R (a : K) := w ((LinearMap.ker (A - a • J)).map B)
    let E := ∑ a ∈ s, |R a - R b|
    E ≤ u (LinearMap.range J) ∧
      (A = J → LinearMap.ker B = LinearMap.ker J → b ≠ 1 → 1 ∈ s →
        E = u (LinearMap.range J)) := by
  sorry

end Graviterra.Exchange
