import TetraStereo.Combinatorics.RankSequence
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact matrix independence on the completion. The matrix entries
are stored in row order. A box means every column lies in the first
relation and every row in the second. The only factorization hypothesis
is on the input codes. Neither a bound on the rate of convergence nor
independence of other pairs of codes is required. -/
namespace Graviterra.RankForcing.Table
open RationalPoints Filter Topology
noncomputable section
variable {U : ℕ → Type} {W V : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℚ V] (T : Table U W) {m n p : ℕ}

/-- Rational matrices for coordinate selection. -/
def selection (σ : Fin m → Fin p) (i : Fin m) (k : Fin p) : ℚ :=
  if k = σ i then 1 else 0

theorem mat_selection (σ : Fin m → Fin p) (z : Fin p → V) :
    mat V (selection σ) z = z ∘ σ := by
  funext i
  simp [mat,selection,ite_smul]

def columns (m n : ℕ) (j : Fin n) : Fin m → Fin (m*n) → ℚ :=
  selection fun i => finProdFinEquiv (i,j)

def rows (m n : ℕ) (i : Fin m) : Fin n → Fin (m*n) → ℚ :=
  selection fun j => finProdFinEquiv (i,j)

/-- A finite conjunction of rational inverse-image tests. The empty
list gives the whole ambient space, including in arity zero. -/
def everyPull (a : U m) : List (Fin m → Fin p → ℚ) → U p
  | [] => T.all p
  | t :: ts => T.meet (T.pull t a) (everyPull a ts)

theorem rawEveryPull (a : U m) (ts : List (Fin m → Fin p → ℚ)) (z : Fin p → W) :
    z ∈ T.raw (T.everyPull a ts) ↔ ∀ t ∈ ts, mat W t z ∈ T.raw a := by
  induction ts with
  | nil => simp [everyPull,T.rawAll]
  | cons t ts ih =>
    simp [everyPull,T.rawMeet,T.rawPull,Submodule.mem_inf,Submodule.mem_comap,ih]

theorem relEveryPull (a : U m) (ts : List (Fin m → Fin p → ℚ)) (z : Fin p → T.Space) :
    z ∈ T.representation.rel (T.everyPull a ts) ↔
      ∀ t ∈ ts, mat T.Space t z ∈ T.representation.rel a := by
  induction ts with
  | nil => simp [everyPull,T.representation.top]
  | cons t ts ih =>
    simp [everyPull,T.representation.inf,T.representation.comap,
      Submodule.mem_inf,Submodule.mem_comap,ih]

/-- The term uses only the allowed rational operations. -/
def box (a : U m) (b : U n) : U (m*n) :=
  T.meet (T.everyPull a (List.ofFn (columns m n)))
    (T.everyPull b (List.ofFn (rows m n)))

/-- The concrete submodule described by the column and row conditions. -/
def boxSpace (a : Rel V m) (b : Rel V n) : Rel V (m*n) where
  carrier := {z |
    (∀ j, (fun i => z (finProdFinEquiv (i,j))) ∈ a) ∧
    (∀ i, (fun j => z (finProdFinEquiv (i,j))) ∈ b)}
  zero_mem' := ⟨fun _ => a.zero_mem,fun _ => b.zero_mem⟩
  add_mem' := fun hx hy =>
    ⟨fun j => a.add_mem (hx.1 j) (hy.1 j),fun i => b.add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' := fun c _ hx =>
    ⟨fun j => a.smul_mem c (hx.1 j),fun i => b.smul_mem c (hx.2 i)⟩

theorem mem_boxSpace (a : Rel V m) (b : Rel V n) (z : Fin (m*n) → V) :
    z ∈ boxSpace a b ↔
      (∀ j, (fun i => z (finProdFinEquiv (i,j))) ∈ a) ∧
      (∀ i, (fun j => z (finProdFinEquiv (i,j))) ∈ b) := Iff.rfl

theorem rawBox (a : U m) (b : U n) :
    T.raw (T.box a b) = boxSpace (T.raw a) (T.raw b) := by
  ext z
  simp only [box,T.rawMeet,Submodule.mem_inf,T.rawEveryPull,List.forall_mem_ofFn_iff,
    columns,rows,mat_selection,mem_boxSpace]
  rfl

theorem relBox (a : U m) (b : U n) :
    T.representation.rel (T.box a b) =
      boxSpace (T.representation.rel a) (T.representation.rel b) := by
  ext z
  simp only [box,T.representation.inf,Submodule.mem_inf,T.relEveryPull,
    List.forall_mem_ofFn_iff,columns,rows,mat_selection,mem_boxSpace]
  rfl

/-- Evaluation on every stage commutes with the term. -/
theorem stageEveryPull (a : T.Seq m) (ts : List (Fin m → Fin p → ℚ)) (k : ℕ) :
    (T.seqTable.everyPull a ts).val k = T.everyPull (a.val k) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    exact congrArg (T.meet (T.pull t (a.val k))) ih

theorem stageBox (a : T.Seq m) (b : T.Seq n) (k : ℕ) :
    (T.seqTable.box a b).val k = T.box (a.val k) (b.val k) :=
  congrArg₂ T.meet (T.stageEveryPull a (List.ofFn (columns m n)) k)
    (T.stageEveryPull b (List.ofFn (rows m n)) k)

/-- Exact preservation of an independence equation under completion. -/
theorem boxRank (a : T.Seq m) (b : T.Seq n)
    (h : ∀ k, T.r (T.box (a.val k) (b.val k)) = T.r (a.val k) * T.r (b.val k)) :
    T.seqTable.r (T.seqTable.box a b) = T.seqTable.r a * T.seqTable.r b := by
  apply tendsto_nhds_unique_of_eventuallyEq (T.limR_spec (T.seqTable.box a b))
    ((T.limR_spec a).mul (T.limR_spec b))
  exact Eventually.of_forall fun k => (congrArg T.r (T.stageBox a b k)).trans (h k)

/-- The completed box is the actual submodule of matrices, and every
code for that same submodule receives the exact product rank. -/
theorem representedBox (a : T.Seq m) (b : T.Seq n)
    (h : ∀ k, T.r (T.box (a.val k) (b.val k)) = T.r (a.val k) * T.r (b.val k)) :
    let r := T.seqTable.representation
    let B := boxSpace (r.rel a) (r.rel b)
    r.rel (T.seqTable.box a b) = B ∧
      ∀ c : T.Seq (m*n), r.rel c = B → T.seqTable.r c = T.seqTable.r a * T.seqTable.r b := by
  intro r B
  have e : r.rel (T.seqTable.box a b) = B := T.seqTable.relBox a b
  exact ⟨e,fun c hc => (r.rankEq _ _ (hc.trans e.symm)).trans (T.boxRank a b h)⟩

#print axioms rawBox
#print axioms relBox
#print axioms stageBox
#print axioms boxRank
#print axioms representedBox
end
end Graviterra.RankForcing.Table
