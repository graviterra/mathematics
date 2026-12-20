import TetraStereo.Combinatorics.StrictRanks

/-!
Finite syntax with unary marks. A product of tests preserves every term
and reflects the simultaneous order. For universal inclusion a small
family suffices: choose one refuting test per failed pair of terms.
This choice supplies ordinary raw rational subspaces for the abstract
rank table, without assuming a faithful interpretation of the ranks.
-/
namespace Graviterra.RankForcing
open RationalPoints
noncomputable section
open Classical

inductive Term (Λ : Type) : ℕ → Type where
  | all (n : ℕ) : Term Λ n
  | zero (n : ℕ) : Term Λ n
  | gen (l : Λ) : Term Λ 1
  | meet {n : ℕ} (a b : Term Λ n) : Term Λ n
  | join {n : ℕ} (a b : Term Λ n) : Term Λ n
  | push {m n : ℕ} (t : Fin m → Fin n → ℚ) (a : Term Λ n) : Term Λ m
  | pull {m n : ℕ} (t : Fin m → Fin n → ℚ) (a : Term Λ m) : Term Λ n

namespace Term

variable {I Λ : Type} {n m : ℕ}

structure Test (Λ : Type) where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℚ V]
  mark : Λ → Rel V 1

attribute [instance] Test.group Test.module

def eval (X : Test Λ) : ∀ {n}, Term Λ n → Rel X.V n
  | _, .all _ => ⊤
  | _, .zero _ => ⊥
  | _, .gen l => X.mark l
  | _, .meet a b => eval X a ⊓ eval X b
  | _, .join a b => eval X a ⊔ eval X b
  | _, .push t a => (eval X a).map (mat X.V t)
  | _, .pull t a => (eval X a).comap (mat X.V t)

section Product
variable (X : I → Test Λ)

abbrev Space := ∀ i, (X i).V

def aggregate : Test Λ where
  V := Space X
  mark l := {
    carrier := {x | ∀ i, (fun j => x j i) ∈ (X i).mark l}
    zero_mem' := fun i => ((X i).mark l).zero_mem
    add_mem' := by intro x y hx hy i; exact ((X i).mark l).add_mem (hx i) (hy i)
    smul_mem' := fun c _ hx i => ((X i).mark l).smul_mem c (hx i) }

lemma matrixAt (t : Fin m → Fin n → ℚ) (x : Fin n → Space X) (i : I) :
    (fun j => mat (Space X) t x j i) = mat (X i).V t (fun j => x j i) := by
  funext j
  simp [mat,Finset.sum_apply]

/-- Product commutation for the whole language, including existential witnesses. -/
theorem aggregate_iff (a : Term Λ n) (x : Fin n → Space X) :
    x ∈ eval (aggregate X) a ↔ ∀ i, (fun j => x j i) ∈ eval (X i) a := by
  induction a with
  | all n => simp [eval]
  | zero n =>
    simp only [eval, Submodule.mem_bot]
    constructor
    · rintro rfl i; rfl
    intro h
    funext j i
    exact congrFun (h i) j
  | gen l => exact Iff.rfl
  | meet a b ha hb =>
    simp only [eval, Submodule.mem_inf, ha, hb, forall_and]
  | join a b ha hb =>
    simp only [eval]
    constructor
    · intro hx i
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨_,(ha y).mp hy i,_,(hb z).mp hz i,rfl⟩
    intro h
    choose y hy z hz he using fun i => Submodule.mem_sup.mp (h i)
    exact Submodule.mem_sup.mpr ⟨fun j i => y i j, (ha _).mpr hy,
      fun j i => z i j, (hb _).mpr hz, funext fun j => funext fun i => congrFun (he i) j⟩
  | push t a ha =>
    simp only [eval]
    constructor
    · intro h i
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp h
      exact Submodule.mem_map.mpr ⟨_,(ha _).mp hy i,(matrixAt X t y i).symm⟩
    intro h
    choose y hy he using fun i => Submodule.mem_map.mp (h i)
    refine Submodule.mem_map.mpr ⟨fun j i => y i j, (ha _).mpr hy, ?_⟩
    funext j i
    exact congrFun ((matrixAt X t (fun k l => y l k) i).trans (he i)) j
  | pull t a ha =>
    simp only [eval,Submodule.mem_comap]
    exact (ha _).trans (forall_congr' fun i => by rw [← matrixAt X t x i]; exact Iff.rfl)

def Across (a b : Term Λ n) : Prop := ∀ i, eval (X i) a ≤ eval (X i) b

theorem aggregate_le (a b : Term Λ n) :
    eval (aggregate X) a ≤ eval (aggregate X) b ↔ Across X a b := by
  constructor
  · intro h i x hx
    let y : Fin n → Space X := fun j => Pi.single i (x j)
    have hy : y ∈ eval (aggregate X) a := by
      apply (aggregate_iff X a y).mpr
      intro k
      by_cases e : k = i
      · subst k; simpa [y] using hx
      simpa only [y,Pi.single_eq_of_ne e] using (eval (X k) a).zero_mem
    simpa [y] using (aggregate_iff X b y).mp (h hy) i
  intro h x hx
  exact (aggregate_iff X b _).mpr fun i => h i ((aggregate_iff X a _).mp hx i)
end Product

structure Rules (Λ : Type) (sub : ∀ {n}, Term Λ n → Term Λ n → Prop) where
  r : ∀ {n}, Term Λ n → ℝ
  zero : ∀ n, r (.zero n) = 0
  norm : ∀ n, r (.all n) = n
  mono : ∀ {n} {a b : Term Λ n}, sub a b → r a ≤ r b
  modular : ∀ {n} (a b : Term Λ n), r (.meet a b) + r (.join a b) = r a + r b
  matrix : ∀ {m n} (t : Fin m → Fin n → ℚ) (a : Term Λ n) (b : Term Λ m),
    r (.join (.push t a) b) - r b = r a - r (.meet a (.pull t b))

/-- Any small family of tests is sufficient if the input ranks respect
all simultaneous inclusions on precisely that family. -/
def table (X : I → Test Λ) (R : Rules Λ (Across X)) : Table (Term Λ) (Space X) where
  raw := eval (aggregate X)
  r := R.r
  all := all
  zero := zero
  join := join
  meet := meet
  push := push
  pull := pull
  rawAll _ := rfl
  rawZero _ := rfl
  rawJoin _ _ := rfl
  rawMeet _ _ := rfl
  rawPush _ _ := rfl
  rawPull _ _ := rfl
  norm := R.norm
  mono h := R.mono ((aggregate_le X _ _).mp h)
  modular := R.modular
  matrix := R.matrix

theorem table_zero (X : I → Test Λ) (R : Rules Λ (Across X)) (n : ℕ) :
    (table X R).r ((table X R).zero n) = 0 := R.zero n

/-- Quantify over all assignments in all small rational spaces. -/
def Valid (a b : Term Λ n) : Prop := ∀ X : Test Λ, eval X a ≤ eval X b

abbrev Query (Λ : Type) := Σ n, Term Λ n × Term Λ n

/-- A single test per ordered pair suffices, including every arity.
A valid comparison may use any test, for example the trivial marks on ℚ. -/
def witness (q : Query Λ) : Test Λ :=
  if h : ∃ X : Test Λ, ¬eval X q.2.1 ≤ eval X q.2.2 then h.choose
  else { V := ℚ, mark := fun _ => ⊥ }

theorem small_iff (a b : Term Λ n) :
    Across witness a b ↔ Valid a b := by
  constructor
  · intro h X
    by_contra he
    have bad : ∃ Y : Test Λ, ¬eval Y a ≤ eval Y b := ⟨X,he⟩
    have hw := h ⟨n,a,b⟩
    have eq : witness ⟨n,a,b⟩ = bad.choose := by simp [witness,bad]
    rw [eq] at hw
    exact bad.choose_spec hw
  exact fun h i => h (witness i)

variable (R : Rules Λ Valid)

def tested : Rules Λ (Across witness) where
  r := R.r
  zero := R.zero
  norm := R.norm
  mono h := R.mono ((small_iff _ _).mp h)
  modular := R.modular
  matrix := R.matrix

/-- No raw interpretation is required as an input here. -/
def universal : Table (Term Λ) (Space (witness (Λ := Λ))) := table witness (tested R)

theorem universal_zero (n : ℕ) :
    (universal R).r ((universal R).zero n) = 0 := R.zero n

theorem raw_iff (a b : Term Λ n) :
    (universal R).raw a ≤ (universal R).raw b ↔ Valid a b :=
  (aggregate_le witness a b).trans (small_iff a b)

/-- After passing from the raw to the strict realization, inclusion
is tested by the directed rank defect instead of universal validity. -/
theorem realized_iff (a b : Term Λ n) :
    (universal R).representation.rel a ≤ (universal R).representation.rel b ↔
      R.r a - R.r (.meet a b) = 0 :=
  (universal R).representation.inc a b

#print axioms aggregate_iff
#print axioms aggregate_le
#print axioms table
#print axioms universal
#print axioms raw_iff
#print axioms realized_iff
end Term
end
end Graviterra.RankForcing
