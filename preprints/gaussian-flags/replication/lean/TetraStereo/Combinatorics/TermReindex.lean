import TetraStereo.Combinatorics.TermContinuity

/-! # Test a diagram inside a larger family of readings

The diagram need not be injective. Repeated labels and all matrix
coefficients are retained.
-/
namespace Graviterra.RankForcing
variable {κ ι : Type} {n : ℕ}

def Term.reindex (j : κ → ι) : ∀ {n}, Term κ n → Term ι n
  | _, .zero k => .zero k
  | _, .all k => .all k
  | _, .gen i => .gen (j i)
  | _, .meet a b => .meet (reindex j a) (reindex j b)
  | _, .join a b => .join (reindex j a) (reindex j b)
  | _, .push t a => .push t (reindex j a)
  | _, .pull t a => .pull t (reindex j a)

theorem Table.run_reindex {U : ℕ → Type} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Table U W) (x : ι → U 1) (j : κ → ι) (a : Term κ n) :
    T.run x (Term.reindex j a) = T.run (fun i => x (j i)) a := by
  induction a <;> simp only [Table.run,Term.reindex, *]

#print axioms Table.run_reindex
end Graviterra.RankForcing
