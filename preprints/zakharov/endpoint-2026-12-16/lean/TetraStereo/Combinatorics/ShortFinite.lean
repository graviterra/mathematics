import TetraStereo.Combinatorics.ShortTree
import Mathlib.Data.Finite.Sigma

/-!
# Finiteness of bounded test trees

The row count and every integer entry range over finite sets. For a fixed
node, the choices at the next level form a finite dependent product indexed
by its children. This yields one finite list independent of the field and
the points. The list is classical and makes no efficiency assertion.
-/

namespace Zakharov.Short.Tree

open scoped Classical

private abbrev Root (n t : ℕ) (ι : Type) [Fintype ι] :=
  {A : Matrix (Fin (t+1)) ι ℤ // Rows n A ∧ terminal A}

private theorem finite_root (n t : ℕ) (ι : Type) [Fintype ι] : Finite (Root n t ι) := by
  let box (i : Fin (t+1)) := Finset.Icc (-(bounds n t i : ℤ)) (bounds n t i : ℤ)
  let f : Root n t ι → (i : Fin (t+1)) → ι → ↥(box i) := fun A i j =>
    ⟨A.val i j, Finset.mem_Icc.mpr (abs_le.mp (by
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr (A.property.1.bound i j)))⟩
  apply Finite.of_injective f
  intro A B he
  apply Subtype.ext
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun he i) j)

private abbrev Choices (n k : ℕ) (ι : Type) [Fintype ι] :=
  Σ t : Fin (k+2), Σ A : Root n t.val ι, ∀ S : Subtype (child A.val), Tree n k ↥S.val

private def assemble {n k : ℕ} {ι : Type} [Fintype ι] (u : Choices n k ι) :
    Tree n (k+1) ι :=
  .node u.2.1.val (Nat.le_of_lt_succ u.1.isLt) u.2.1.property.1 u.2.1.property.2 u.2.2

private theorem onto {n k : ℕ} {ι : Type} [Fintype ι] :
    Function.Surjective (assemble (n := n) (k := k) (ι := ι)) := by
  intro T
  cases T with
  | @node _ t _ _ A ht ha stop below =>
    exact ⟨⟨⟨t,Nat.lt_succ_of_le ht⟩,⟨A,ha,stop⟩,below⟩,rfl⟩

/-- There are only finitely many possible certificates at each height. -/
theorem finite (n k : ℕ) (ι : Type) [Fintype ι] : Finite (Tree n k ι) := by
  induction k generalizing ι with
  | zero =>
    letI : IsEmpty (Tree n 0 ι) := ⟨by intro T; cases T⟩
    infer_instance
  | succ k ih =>
    letI (t : ℕ) : Finite (Root n t ι) := finite_root n t ι
    letI (κ : Type) [Fintype κ] : Finite (Tree n k κ) := ih κ
    exact Finite.of_surjective assemble onto

attribute [instance] finite

/-- One list contains every test tree, without knowing the source or target. -/
theorem list_exists (n k : ℕ) (ι : Type) [Fintype ι] :
    ∃ L : List (Tree n k ι), L.Nodup ∧ ∀ T : Tree n k ι, T ∈ L := by
  letI := Fintype.ofFinite (Tree n k ι)
  exact ⟨Finset.univ.toList, Finset.nodup_toList _, fun T => by simp⟩

assert_kernel_only finite
assert_kernel_only list_exists
#print axioms Zakharov.Short.Tree.list_exists

end Zakharov.Short.Tree
