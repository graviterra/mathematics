import TetraStereo.Combinatorics.LeapGermPose
import Mathlib.Logic.Relation

/-! # The ring chain and its unit connectors at the rational pose -/
namespace TetraStereo.Combinatorics.Universal.LeapGerm

abbrev Block (n : ℕ) := Option (Fin n)
abbrev Atom (n : ℕ) := Block n × Fin 8

variable {n : ℕ}

def src : Fin 8 → Fin 8 := ![0,1,2,3,4,5,0,1]
def dst : Fin 8 → Fin 8 := ![1,2,3,4,5,0,6,7]

def level : Block n → ℕ
  | none => 0
  | some i => i.val+1

def leave : Block n → Fin 8
  | none => 5
  | some _ => 2

inductive Edge : Atom n → Atom n → Prop
  | inside (a : Block n) (e : Fin 8) : Edge (a,src e) (a,dst e)
  | bridge (a b : Block n) (h : level b = level a + 1) : Edge (a,leave a) (b,5)

def Adj (x y : Atom n) : Prop := Edge x y ∨ Edge y x

theorem bridge_exact (v : ℚ) (a b : Block n) (h : level b = level a + 1) :
    pose n v b 5 = pose n v a (leave a) + Z := by
  cases b with
  | none => simp [level] at h
  | some i =>
    cases a with
    | none => exact first_link v i (by simpa [level] using h)
    | some j => exact next_link v j i (by simpa [level] using h)

abbrev Walk (x y : Atom n) := Relation.ReflTransGen Adj x y

theorem backwards {x y : Atom n} (h : Walk x y) : Walk y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (Or.symm h) ih

theorem within (a : Block n) (i : Fin 8) : Walk (a,0) (a,i) := by
  have h (e : Fin 8) : Adj (a,src e) (a,dst e) := .inl (.inside a e)
  have one : Walk (a,0) (a,1) := .single (h 0)
  have two : Walk (a,0) (a,2) := one.tail (h 1)
  have three : Walk (a,0) (a,3) := two.tail (h 2)
  have four : Walk (a,0) (a,4) := three.tail (h 3)
  have five : Walk (a,0) (a,5) := four.tail (h 4)
  fin_cases i
  · exact .refl
  · exact one
  · exact two
  · exact three
  · exact four
  · exact five
  · exact .single (h 6)
  · exact one.tail (h 7)

theorem within_ring (a : Block n) (i j : Fin 8) : Walk (a,i) (a,j) :=
  (backwards (within a i)).trans (within a j)

theorem reach (a : Atom n) : Walk (none,5) a := by
  rcases a with ⟨_|i,j⟩
  · exact within_ring _ _ _
  have path (i : Fin n) : Walk (none,5) (some i,5) := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      induction i using Fin.induction with
      | zero => exact .single (.inl (.bridge none (some 0) rfl))
      | succ i ih =>
        have w := ih.trans (within_ring (some i.castSucc) 5 2)
        exact w.tail (.inl (.bridge (some i.castSucc) (some i.succ) rfl))
  exact (path i).trans (within_ring _ _ _)

theorem connected (a b : Atom n) : Relation.ReflTransGen Adj a b :=
  (backwards (reach a)).trans (reach b)

assert_kernel_only connected
assert_kernel_only bridge_exact
end TetraStereo.Combinatorics.Universal.LeapGerm
