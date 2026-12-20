import TetraStereo.Combinatorics.SeedConvolution

/-! Read the finite signed tests in one fixed rational geometry.
The mesh and original rank matches are consequences of substitution
and a single simultaneous relabeling at the generators. -/
namespace Graviterra.Seed
open RankForcing RankForcing.Table SignedOrbit SignedSelection
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
  {n m p : ℕ} {Λ : Type}

variable (T : Table U W)

def test (x : Λ → U 1) : Term.Test Λ where
  V := W
  mark l := T.raw (x l)

theorem evaluates (x : Λ → U 1) (a : Term Λ n) :
    T.raw (T.run x a) = Term.eval (test T x) a := by
  induction a <;> simp only [run,Term.eval,T.rawMeet,T.rawJoin,T.rawZero,T.rawAll,
    T.rawPush,T.rawPull, *] <;> rfl

def read (hz : ∀ k, T.r (T.zero k) = 0) (x : Λ → U 1) : Term.Rules Λ Term.Valid where
  r a := T.r (T.run x a)
  norm := T.norm
  zero := hz
  mono := by
    intro k a b h
    apply T.mono
    rw [evaluates,evaluates]
    exact h (test T x)
  modular a b := T.modular (T.run x a) (T.run x b)
  matrix t a b := T.matrix t (T.run x a) (T.run x b)

theorem runPulls (x : Λ → U 1) (a : Term Λ m) (ts : List (Fin m → Fin p → ℚ)) :
    T.run x (BlockProgram.pulls a ts) = T.everyPull (T.run x a) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (T.meet (T.pull t (T.run x a))) ih

theorem runBox (x : Λ → U 1) (a : Term Λ m) (b : Term Λ n) :
    T.run x (BlockProgram.matrix a b) = T.box (T.run x a) (T.run x b) := by
  simp only [BlockProgram.matrix,run,box,runPulls]

/-- Closure of the chosen marks under all rational operations. -/
inductive Local (x : Label → U 1) (s : Finset ℕ) : ∀ {n}, U n → Prop
  | zero (k) : Local x s (T.zero k)
  | all (k) : Local x s (T.all k)
  | gen {l} : Supported s l → Local x s (x l)
  | meet {k} {a b : U k} : Local x s a → Local x s b → Local x s (T.meet a b)
  | join {k} {a b : U k} : Local x s a → Local x s b → Local x s (T.join a b)
  | push {k j} {a : U k} (t : Fin j → Fin k → ℚ) :
      Local x s a → Local x s (T.push t a)
  | pull {k j} {a : U j} (t : Fin j → Fin k → ℚ) :
      Local x s a → Local x s (T.pull t a)

theorem localRun (x : Label → U 1) {s : Finset ℕ} {a : Term Label n}
    (h : BlockProgram.onBlock Supported s a) : Local T x s (T.run x a) := by
  induction a with
  | zero k => exact .zero _
  | all k => exact .all _
  | gen _ => exact .gen h
  | meet a b u v => exact .meet (u h.1) (v h.2)
  | join a b u v => exact .join (u h.1) (v h.2)
  | push t a u => exact .push _ (u h)
  | pull t a u => exact .pull _ (u h)

def Separated (x : Label → U 1) : Prop :=
  ∀ {s t : Finset ℕ} {k j} {a : U k} {b : U j},
    Disjoint s t → Local T x s a → Local T x t b → T.r (T.box a b) = T.r a * T.r b

theorem independent (hz : ∀ k, T.r (T.zero k) = 0) (x : Label → U 1)
    (h : Separated T x) : BoxTerms.Independent disjointBoxes (read T hz x) := by
  rintro ⟨m,a⟩ ⟨n,b⟩ d ⟨⟨s,t,dis,u,v⟩,rfl⟩
  change T.r (T.run x (BlockProgram.matrix a b)) = _
  rw [runBox]
  exact h dis (localRun T x u) (localRun T x v)

structure Motion where
  f : ∀ {k}, U k → U k
  rank : ∀ {k} (a : U k), T.r (f a) = T.r a
  zero : ∀ k, f (T.zero k) = T.zero k
  all : ∀ k, f (T.all k) = T.all k
  meet : ∀ {k} (a b : U k), f (T.meet a b) = T.meet (f a) (f b)
  join : ∀ {k} (a b : U k), f (T.join a b) = T.join (f a) (f b)
  push : ∀ {k j} (t : Fin j → Fin k → ℚ) (a), f (T.push t a) = T.push t (f a)
  pull : ∀ {k j} (t : Fin j → Fin k → ℚ) (a), f (T.pull t a) = T.pull t (f a)

variable {T} (g : Motion T)

theorem Motion.run (x : Λ → U 1) (a : Term Λ n) :
    T.run (fun l => g.f (x l)) a = g.f (T.run x a) := by
  induction a <;> simp only [Table.run,g.zero,g.all,g.join,g.meet,g.push,g.pull, *]

theorem Motion.invariant (x : Λ → U 1) (hz : ∀ k, T.r (T.zero k) = 0)
    (σ : Equiv.Perm Λ) (h : ∀ l, x (σ l) = g.f (x l)) :
    σ ∈ Term.rankPermutations (read T hz x) := by
  intro k a
  have eq : T.run x (Term.rename σ a) = T.run (fun l => g.f (x l)) a := by
    induction a <;> simp only [Table.run,Term.rename, *]
  change T.r (T.run x (Term.rename σ a)) = _
  rw [eq,g.run,g.rank]
  rfl

theorem substitution (T : Table U W) (x : Λ → U 1) (P : CopyGrid.Plan Λ) (m : ℕ)
    (a : Term Λ n) :
    T.run (fun l => T.run x (CopyGrid.cells P m l)) a =
      T.run x (CopyGrid.replace P m a) := by
  induction a <;> simp only [Table.run,CopyGrid.replace, *]

#print axioms read
#print axioms independent
#print axioms Motion.invariant
#print axioms substitution
end
end Graviterra.Seed
