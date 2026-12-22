import TetraStereo.Gaussian.MatrixSlotsRows
import TetraStereo.Gaussian.MatrixSlotsCompanion

/-!
# Graviterra — finite paths in an old relation modulo a subspace

Use the rows of a tuple for successive values in the relation.
At zero modulo Q the next row is zero modulo Q. The relation may
be partial, and its source and target can both be tuple spaces.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Fixed
open Hat Function ScalarTable ScalarTerms
open Residual

variable {S : Hat.System} {J : Type} {D : Old (Space S)}
  {Q B : Set (J → Space S)} {R : Set (J ⊕ J → Space S)} {k : ℕ}

structure Relation (D : Old (Space S)) (Q : Set (J → Space S))
    (R : Set (J ⊕ J → Space S)) : Prop where
  bottom : Guard D Q
  graph : Guard D R
  contains : ∀ x ∈ Q, ∀ y ∈ Q, Sum.elim x y ∈ R
  unique : ∀ x ∈ Q, ∀ y, Sum.elim x y ∈ R → y ∈ Q

def edge (i : Fin k) : J ⊕ J → Rows k J :=
  Sum.elim (fun j => (i.castSucc,j)) (fun j => (i.succ,j))

def path (B : Set (J → Space S)) (R : Set (J ⊕ J → Space S)) (k : ℕ) :=
  {w : Rows k J → Space S | row 0 w ∈ B} ∩ {w | ∀ i : Fin k, w ∘ edge i ∈ R}

def allRows (Q : Set (J → Space S)) (k : ℕ) :=
  {w : Rows k J → Space S | ∀ i, row i w ∈ Q}

lemma edge_eq (w : Rows k J → Space S) (i : Fin k) :
    w ∘ edge i = Sum.elim (row i.castSucc w) (row i.succ w) := by
  funext j
  cases j <;> rfl

variable (r : Relation D Q R)
include r

lemma Relation.small {w : Rows k J → Space S} (h : w ∈ path B R k)
    (q : row 0 w ∈ Q) : w ∈ allRows Q k := by
  intro i
  induction i using Fin.induction with
  | zero => exact q
  | succ i ih =>
    exact r.unique _ ih _ ((edge_eq w i) ▸ h.2 i)

lemma Relation.path_base (sub : Q ⊆ B) : allRows Q k ⊆ path B R k := by
  intro w hw
  refine ⟨sub (hw 0),?_⟩
  intro i
  rw [edge_eq]
  exact r.contains _ (hw i.castSucc) _ (hw i.succ)

variable [Fintype J]

theorem Relation.paths (h : Guard D B) (k : ℕ) : Guard D (path B R k) :=
  (h.pull (fun j => ((0 : Fin (k+1)),j))).cap
    (Guard.all (Y := fun i : Fin k => {w : Rows k J → Space S | w ∘ edge i ∈ R})
      (fun i => r.graph.pull (edge i)))

omit r in
theorem all_guard (h : Guard D Q) (k : ℕ) : Guard D (allRows Q k) :=
  Guard.all (Y := fun i : Fin (k+1) => {w : Rows k J → Space S | row i w ∈ Q})
    (fun i => h.pull (fun j => (i,j)))

#print axioms Relation.small
#print axioms Relation.path_base
#print axioms Relation.paths
#print axioms all_guard

end Graviterra.MatrixSlots.Fixed
