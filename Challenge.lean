module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.EquivFin

public section

/-!
# Finite reconstruction by tensor powers

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

For each degree m, the free module on m-tuples is quotiented by R m, the
span of additivity and scalar multiplication relations in each slot. P m A
is the span of the classes of tuples with all entries in A. The sum ranges
over alternatives, so the choice of A remains fixed across the m slots.

No finiteness assumption is imposed on the field or on the dimension of V.
The families are nonempty because the empty family and the singleton family
of the zero subspace have identical records in every positive degree.
-/

namespace Graviterra.TensorDetection
open Function Set Finsupp
universe u v

/-- One degree at least as large as the number of maximal alternatives suffices. -/
theorem finite_recovery {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {S : Set (Submodule K V)} {C : Submodule K V} {n : ℕ}
    (hs : S.Finite) (ne : S.Nonempty)
    (size : Set.ncard {A : Submodule K V | Maximal (· ∈ S) A} ≤ n) :
    let R (m : ℕ) : Submodule K ((Fin m → V) →₀ K) :=
      Submodule.span K {z | ∃ (x : Fin m → V) (i : Fin m),
        (∃ a b : V, z = single (Function.update x i (a + b)) (1 : K) -
          (single (Function.update x i a) 1 + single (Function.update x i b) 1)) ∨
        (∃ (r : K) (a : V), z = single (Function.update x i (r • a)) (1 : K) -
          r • single (Function.update x i a) 1)}
    let P (m : ℕ) (A : Submodule K V) :=
      Submodule.span K ((fun x : Fin m → V => (R m).mkQ (single x 1)) ''
        {x : Fin m → V | ∀ i, x i ∈ A})
    P n C ≤ (⨆ A ∈ S, P n A) ↔ ∃ A ∈ S, C ≤ A := by
  sorry

/-- Two families have the same positive-degree records exactly when their maxima agree. -/
theorem finite_classification {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {S T : Set (Submodule K V)} (hs : S.Finite) (ns : S.Nonempty)
    (ht : T.Finite) (nt : T.Nonempty) :
    let R (m : ℕ) : Submodule K ((Fin m → V) →₀ K) :=
      Submodule.span K {z | ∃ (x : Fin m → V) (i : Fin m),
        (∃ a b : V, z = single (Function.update x i (a + b)) (1 : K) -
          (single (Function.update x i a) 1 + single (Function.update x i b) 1)) ∨
        (∃ (r : K) (a : V), z = single (Function.update x i (r • a)) (1 : K) -
          r • single (Function.update x i a) 1)}
    let P (m : ℕ) (A : Submodule K V) :=
      Submodule.span K ((fun x : Fin m → V => (R m).mkQ (single x 1)) ''
        {x : Fin m → V | ∀ i, x i ∈ A})
    (∀ n : ℕ, 0 < n → (⨆ A ∈ S, P n A) = ⨆ A ∈ T, P n A) ↔
      {A : Submodule K V | Maximal (· ∈ S) A} = {A : Submodule K V | Maximal (· ∈ T) A} := by
  sorry

end Graviterra.TensorDetection
