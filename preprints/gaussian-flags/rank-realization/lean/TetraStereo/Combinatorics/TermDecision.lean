import TetraStereo.Combinatorics.TermTable
import TetraStereo.Combinatorics.UniversalPPDecision
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
Compile finite subspace expressions into positive-primitive systems.
The compiler introduces independent witness variables for each child.
For an intersection the two outputs are equated. For an inverse image
the first child is unrestricted and its image is equated to the second.
The resulting Boolean test decides universal validity over rational spaces.
-/
namespace Graviterra
open RationalPoints

namespace UniversalPP.System

variable {Λ V : Type} {n m k : ℕ} [AddCommGroup V] [Module ℚ V]

def good (A : System Λ n) (M : Λ → Submodule ℚ V) (x : Fin A.vars → V) :=
  ∀ i, value x (A.form i) ∈ mark M (A.label i)

def emit (A : System Λ n) (x : Fin A.vars → V) (j : Fin n) := value x (A.out j)

lemma semantics (A : System Λ n) (M : Λ → Submodule ℚ V) (z : Fin n → V) :
    Holds A M z ↔ ∃ x, A.good M x ∧ A.emit x = z := by
  simp only [Holds,good,funext_iff,emit]

lemma value_append (x : Fin n → V) (y : Fin m → V) (a : Fin n → ℚ) (b : Fin m → ℚ) :
    value (Fin.append x y) (Fin.append a b) = value x a + value y b := by
  simp [value_apply,Fin.sum_univ_add]

lemma value_single (x : Fin n → V) (j : Fin n) : value x (Pi.single j 1) = x j := by
  simp [value_apply,Pi.single_apply,ite_smul]

def full (n : ℕ) : System Λ n where
  vars := n
  rows := 0
  label := Fin.elim0
  form := Fin.elim0
  out j := Pi.single j 1

def trivial (n : ℕ) : System Λ n where
  vars := 0
  rows := 0
  label := Fin.elim0
  form := Fin.elim0
  out _ := 0

def unary (l : Λ) : System Λ 1 where
  vars := 1
  rows := 1
  label _ := some l
  form _ := Pi.single 0 1
  out j := Pi.single j 1

variable (M : Λ → Submodule ℚ V)

lemma holds_full (z : Fin n → V) : Holds (full n) M z :=
  ⟨z,fun i => Fin.elim0 i,fun j => value_single z j⟩

lemma holds_trivial (z : Fin n → V) : Holds (trivial n) M z ↔ z = 0 := by
  constructor
  · rintro ⟨x,_,h⟩
    funext j
    exact (h j).symm.trans (map_zero (value x))
  rintro rfl
  exact ⟨0,fun i => Fin.elim0 i,fun _ => map_zero _⟩

lemma holds_unary (l : Λ) (z : Fin 1 → V) : Holds (unary l) M z ↔ z 0 ∈ M l := by
  constructor
  · rintro ⟨x,h,g⟩
    rw [← g 0]
    exact h (0 : Fin 1)
  intro h
  refine ⟨z,fun _ => ?_,fun j => value_single z j⟩
  change value z (Pi.single 0 1) ∈ M l
  rwa [value_single]

/-- Independent variable slots for both child systems. Only the optional
extra equations can relate the two groups of slots. -/
def combine (A : System Λ n) (B : System Λ m)
    (eqs : Fin k → Fin (A.vars + B.vars) → ℚ)
    (out : Fin n → Fin (A.vars + B.vars) → ℚ) : System Λ n where
  vars := A.vars + B.vars
  rows := A.rows + B.rows + k
  label := Fin.append (Fin.append A.label B.label) (fun _ => none)
  form := Fin.append (Fin.append (fun i => Fin.append (A.form i) 0)
    (fun i => Fin.append 0 (B.form i))) eqs
  out := out

omit [AddCommGroup V] [Module ℚ V] in
lemma exists_append (P : (Fin (n+m) → V) → Prop) :
    (∃ v, P v) ↔ ∃ x y, P (Fin.append (m := n) (n := m) x y) := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => v (i.castAdd m), fun j => v (j.natAdd n), ?_⟩
    rwa [Fin.append_castAdd_natAdd]
  rintro ⟨x,y,h⟩
  exact ⟨_,h⟩

lemma holds_combine (A : System Λ n) (B : System Λ m)
    (eqs : Fin k → Fin (A.vars + B.vars) → ℚ)
    (out : Fin n → Fin (A.vars + B.vars) → ℚ) (z : Fin n → V) :
    Holds (combine A B eqs out) M z ↔
    ∃ (x : Fin A.vars → V) (y : Fin B.vars → V),
      A.good M x ∧ B.good M y ∧
      (∀ i, value (Fin.append x y) (eqs i) = 0) ∧
      (∀ j, value (Fin.append x y) (out j) = z j) := by
  unfold Holds combine
  dsimp only
  rw [exists_append]
  simp only [Fin.forall_fin_add,Fin.append_left,Fin.append_right,value_append,
    map_zero,zero_add,add_zero,mark,Submodule.mem_bot,good,and_assoc]

def addOut (A B : System Λ n) : System Λ n :=
  combine A B (k := 0) Fin.elim0 (fun i => Fin.append (A.out i) (B.out i))

lemma holds_addOut (A B : System Λ n) (z : Fin n → V) :
    Holds (A.addOut B) M z ↔ ∃ a, Holds A M a ∧ ∃ b, Holds B M b ∧ a + b = z := by
  rw [addOut,holds_combine]
  constructor
  · rintro ⟨x,y,hx,hy,_,h⟩
    refine ⟨A.emit x,(semantics _ _ _).mpr ⟨x,hx,rfl⟩,
      B.emit y,(semantics _ _ _).mpr ⟨y,hy,rfl⟩,?_⟩
    funext j
    simpa only [value_append] using h j
  rintro ⟨a,ha,b,hb,rfl⟩
  obtain ⟨x,hx,rfl⟩ := (semantics _ _ _).mp ha
  obtain ⟨y,hy,rfl⟩ := (semantics _ _ _).mp hb
  exact ⟨x,y,hx,hy,fun i => Fin.elim0 i,fun j => value_append _ _ _ _⟩

/-- Linear substitution into a child output. -/
def imageOut (t : Fin m → Fin n → ℚ) (A : System Λ n) : System Λ m where
  vars := A.vars
  rows := A.rows
  label := A.label
  form := A.form
  out j := value A.out (t j)

lemma emit_image (t : Fin m → Fin n → ℚ) (A : System Λ n) (x : Fin A.vars → V) :
    (imageOut t A).emit x = mat V t (A.emit x) := by
  funext i
  exact (value_map (value x) A.out (t i)).symm

lemma holds_image (t : Fin m → Fin n → ℚ) (A : System Λ n) (z : Fin m → V) :
    Holds (imageOut t A) M z ↔ ∃ a, Holds A M a ∧ mat V t a = z := by
  rw [semantics]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨A.emit x,(semantics _ _ _).mpr ⟨x,hx,rfl⟩,(emit_image t A x).symm⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨x,hx,rfl⟩ := (semantics _ _ _).mp ha
  exact ⟨x,hx,emit_image t A x⟩

def fiber (t : Fin m → Fin n → ℚ) (A : System Λ n) (B : System Λ m) : System Λ n :=
  combine A B (fun i => Fin.append ((imageOut t A).out i) (-B.out i))
    (fun j => Fin.append (A.out j) 0)

lemma holds_fiber (t : Fin m → Fin n → ℚ) (A : System Λ n) (B : System Λ m) (z : Fin n → V) :
    Holds (fiber t A B) M z ↔ Holds A M z ∧ Holds B M (mat V t z) := by
  rw [fiber,holds_combine,semantics,semantics]
  simp only [value_append,map_neg,map_zero,add_zero,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · rintro ⟨x,y,hx,hy,h,g⟩
    have ha : A.emit x = z := funext g
    have hb : (imageOut t A).emit x = B.emit y := funext h
    exact ⟨⟨x,hx,ha⟩,⟨y,hy,by rw [← hb,emit_image,ha]⟩⟩
  rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,h⟩⟩
  refine ⟨x,y,hx,hy,?_,fun _ => rfl⟩
  exact congrFun ((emit_image t A x).trans h.symm)

def ident (n : ℕ) (i : Fin n) : Fin n → ℚ := Pi.single i 1

lemma mat_ident (z : Fin n → V) : mat V (ident n) z = z :=
  funext (value_single z)

end UniversalPP.System

namespace RankForcing.Term
open UniversalPP

variable {Λ V : Type} {n : ℕ}

/-- The numerical systems use unary submodules of V where the syntax
uses unary relations on tuples of length one. -/
def Test.marks (X : Test Λ) (l : Λ) : Submodule ℚ X.V :=
  (X.mark l).comap (LinearMap.pi (fun _ : Fin 1 => LinearMap.id))

lemma Test.mem_marks (X : Test Λ) (l : Λ) (z : Fin 1 → X.V) :
    z 0 ∈ X.marks l ↔ z ∈ X.mark l := by
  change (fun _ : Fin 1 => z 0) ∈ X.mark l ↔ _
  rw [show (fun _ : Fin 1 => z 0) = z by funext i; rw [Subsingleton.elim i 0]]

def Test.ofMarks [AddCommGroup V] [Module ℚ V] (M : Λ → Submodule ℚ V) : Test Λ where
  V := V
  mark l := (M l).comap (LinearMap.proj (0 : Fin 1))

lemma Test.ofMarks_marks [AddCommGroup V] [Module ℚ V] (M : Λ → Submodule ℚ V) :
    (Test.ofMarks M).marks = M := by
  funext l
  ext x
  rfl

/-- Finite compiler. No ambient space or choice of marked subspaces
is involved in its execution. -/
def compile : ∀ {n}, Term Λ n → System Λ n
  | _, .all n => System.full n
  | _, .zero n => System.trivial n
  | _, .gen l => System.unary l
  | _, .meet a b => System.fiber (System.ident _) (compile a) (compile b)
  | _, .join a b => System.addOut (compile a) (compile b)
  | _, .push t a => System.imageOut t (compile a)
  | _, .pull t a => System.fiber t (System.full _) (compile a)

theorem compile_iff (X : Test Λ) (a : Term Λ n) (z : Fin n → X.V) :
    Holds (compile a) X.marks z ↔ z ∈ eval X a := by
  induction a with
  | all n => simp [compile,eval,System.holds_full]
  | zero n => simp [compile,eval,System.holds_trivial]
  | gen l => simp [compile,eval,System.holds_unary,Test.mem_marks]
  | meet a b ha hb =>
    simp only [compile,eval,System.holds_fiber,System.mat_ident,ha,hb,Submodule.mem_inf]
  | join a b ha hb =>
    simp only [compile,eval,System.holds_addOut,ha,hb,Submodule.mem_sup]
  | push t a ha => simp only [compile,eval,System.holds_image,ha,Submodule.mem_map]
  | pull t a ha =>
    simp only [compile,eval,System.holds_fiber,System.holds_full,true_and,ha,Submodule.mem_comap]

theorem valid_iff_includes (a b : Term Λ n) :
    Valid a b ↔ Includes (compile a) (compile b) := by
  constructor
  · intro h V _ _ M z hz
    have ha := compile_iff (Test.ofMarks M) a z
    have hb := compile_iff (Test.ofMarks M) b z
    rw [Test.ofMarks_marks] at ha hb
    exact hb.mpr (h _ (ha.mp hz))
  intro h X z hz
  exact (compile_iff X b z).mp (h _ X.marks z ((compile_iff X a z).mpr hz))

variable [DecidableEq Λ]

/-- Boolean universal inclusion on the original terms. -/
def check (a b : Term Λ n) : Bool := (compile a).check (compile b)

theorem check_iff (a b : Term Λ n) : check a b = true ↔ Valid a b :=
  ((compile a).check_iff (compile b)).trans (valid_iff_includes a b).symm

instance (a b : Term Λ n) : Decidable (Valid a b) :=
  decidable_of_iff _ (check_iff a b)

theorem valid_iff_point (a b : Term Λ n) :
    Valid a b ↔ Holds (compile b) (compile a).marks (compile a).point :=
  (valid_iff_includes a b).trans (inclusion_iff _ _)

/-- When validity fails, the compiler gives an explicit test and
point refuting it, built from the first term alone. -/
def counter (a : Term Λ n) : Test Λ := Test.ofMarks (compile a).marks

theorem refutes {a b : Term Λ n} (h : check a b = false) :
    (compile a).point ∈ eval (counter a) a ∧ (compile a).point ∉ eval (counter a) b := by
  obtain ⟨ha,hb⟩ := (compile a).witness (compile b) h
  have fa := compile_iff (Test.ofMarks (compile a).marks) a (compile a).point
  have fb := compile_iff (Test.ofMarks (compile a).marks) b (compile a).point
  rw [Test.ofMarks_marks] at fa fb
  exact ⟨fa.mp ha,mt fb.mpr hb⟩

#print axioms compile_iff
#print axioms valid_iff_point
#print axioms check_iff
#print axioms refutes


namespace Examples
private def scalar (x : ℚ) : Fin 1 → Fin 1 → ℚ := fun _ _ => x
private def first : Term Bool 1 := .gen true
private def second : Term Bool 1 := .gen false

#guard check (.meet first second) first
#guard check first (.join first second)
#guard !(check first second)
#guard check (.push (scalar 0) first) (.zero 1)
#guard check (.all 1) (.pull (scalar 0) first)
#guard !(check (.all 1) (.pull (scalar 2) first))
#guard decide (Valid first (.push (scalar (1/2)) first))
#guard decide (Valid (.pull (scalar (-3)) first) first)
#guard decide (Valid (.all 0 : Term Bool 0) (.zero 0))
end Examples

end RankForcing.Term
end Graviterra
