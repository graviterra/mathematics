import TetraStereo.Combinatorics.SeedRowCode

/-! One harmonic family per label. The action is a diagonal finite
permutation, and products live on disjoint enlarged supports. -/
namespace Graviterra.Seed.Base
open RankForcing SignedOrbit SignedSelection Harmonic
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W] {T : Table U W}
    (B : Base T) {n : ℕ}

def entry (n : ℕ) (l : Label) := B.F (rowCode n l) l.threshold

theorem atLevel (n : ℕ) (l : Label) (p : ℚ) :
    B.entry n (relevel l p) = B.F (rowCode n l) p := by
  rw [entry,rowAt]
  rfl

theorem fromRow {s : Finset ℕ} {k : ℕ} {a : U k} (h : Local T (B.entry n) s a) :
    FromBlock T B.F (inRows (n+1) s) a := by
  induction h with
  | zero => exact .zero _
  | all => exact .all _
  | gen u => exact .gen _ (rowOn u n)
  | meet _ _ u v => exact .meet u v
  | join _ _ u v => exact .join u v
  | push t _ u => exact .push t u
  | pull t _ u => exact .pull t u

theorem apart (n : ℕ) : Separated T (B.entry n) :=
  fun d h k => B.prod (inRows_disjoint _ _ d) (B.fromRow h) (B.fromRow k)

def stage : Diagram T B.μ B.entry where
  zero := B.zero
  moments := B.moments
  sep := B.apart
  move n g := B.move (Seed.diagonal (n+1) g)
  act n g l := by unfold entry; rw [B.act,rowAction,rename_threshold]
  bit n j s := B.F (rowCode n (mark j s 0))
  primitive n j s p := B.atLevel n (mark j s 0) p
  anti n j s := B.anti (rowOn (mark_supported (Finset.mem_singleton_self j) s _) n)
  signs := B.opposite

#print axioms apart
#print axioms stage
end
end Graviterra.Seed.Base
