import TetraStereo.Combinatorics.TermReindex

/-! # Restricting a rank table along an arbitrary label map

A test on the target labels induces a test on the source by composing
the marks. Universal inclusions therefore survive even if labels merge.
-/
namespace Graviterra.Scope
open RankForcing
noncomputable section
variable {Λ Γ Ξ : Type} {n : ℕ}

private def restrictTest (X : Term.Test Γ) (f : Λ → Γ) : Term.Test Λ where
  V := X.V
  mark i := X.mark (f i)

private theorem restrict_eval (X : Term.Test Γ) (f : Λ → Γ) (a : Term Λ n) :
    Term.eval X (a.reindex f) = Term.eval (restrictTest X f) a := by
  induction a <;> simp only [Term.eval,Term.reindex, *] <;> rfl

def pull (R : Term.Rules Γ Term.Valid) (f : Λ → Γ) : Term.Rules Λ Term.Valid where
  r a := R.r (a.reindex f)
  zero := R.zero
  norm := R.norm
  mono := by
    intro k a b h
    apply R.mono
    intro X
    rw [restrict_eval,restrict_eval]
    exact h (restrictTest X f)
  modular a b := R.modular (a.reindex f) (b.reindex f)
  matrix t a b := R.matrix t (a.reindex f) (b.reindex f)

theorem reindex_twice (a : Term Λ n) (f : Λ → Γ) (g : Γ → Ξ) :
    (a.reindex f).reindex g = a.reindex (g ∘ f) := by
  induction a <;> simp only [Term.reindex,Function.comp_apply, *]

#print axioms pull
#print axioms reindex_twice
end
end Graviterra.Scope
