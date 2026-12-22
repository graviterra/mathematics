module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

public section

open Polynomial

/-!
# Graviterra · Graph code for a power substitution

Theorem 1 of *One subspace detects a hidden rational function*.
The field L is a field of fractions of K[X]. Its indeterminate acts
on two nonzero vector spaces V and W. The additive isomorphism T
respects constants and intertwines X with X raised to e.

Observe the image of the graph of T under simultaneous multiplication
by a nonzero rational function. Two images agree exactly when the
quotient is constant. Otherwise their intersection is zero and their
sum is the entire product.
-/

namespace Graviterra.Probe

theorem graph_code
    (K L : Type*) [Field K] [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module L V] [Module L W] [Nontrivial V]
    (T : V ≃+ W) (e : ℕ) (he : 1 < e)
    (constant : ∀ (c : K) (x : V),
      T (algebraMap K[X] L (C c) • x) = algebraMap K[X] L (C c) • T x)
    (power : ∀ x : V,
      T (algebraMap K[X] L X • x) = (algebraMap K[X] L X) ^ e • T x)
    (a b : L) (ha : a ≠ 0) (hb : b ≠ 0) :
    let S := {z : V × W | z.2 = T z.1}
    let image (c : L) := (fun z : V × W => (c • z.1, c • z.2)) '' S
    (image a = image b ↔ ∃ r : K, a / b = algebraMap K[X] L (C r)) ∧
      (image a ≠ image b →
        image a ∩ image b = {0} ∧
        ∀ z : V × W, ∃ u ∈ image a, ∃ v ∈ image b, u + v = z) := by
  sorry

end Graviterra.Probe
