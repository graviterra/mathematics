import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Rat.Defs

/-!
A finite positive-primitive system in a rational vector space with unary
subspace symbols. A row with no label is an equation to zero. All rows
with the same label use the same subspace. The output is a tuple of forms.
-/
namespace Graviterra.UniversalPP

structure System (Λ : Type*) (n : ℕ) where
  vars : ℕ
  rows : ℕ
  label : Fin rows → Option Λ
  form : Fin rows → Fin vars → ℚ
  out : Fin n → Fin vars → ℚ

variable {Λ V W : Type*} {n d : ℕ}
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def mark (M : Λ → Submodule ℚ V) : Option Λ → Submodule ℚ V
  | none => ⊥
  | some l => M l

def value (x : Fin d → V) : (Fin d → ℚ) →ₗ[ℚ] V where
  toFun a := ∑ i, a i • x i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum, mul_smul]

lemma value_apply (x : Fin d → V) (a : Fin d → ℚ) :
    value x a = ∑ i, a i • x i := rfl

lemma value_map (f : V →ₗ[ℚ] W) (x : Fin d → V) (a : Fin d → ℚ) :
    value (fun i => f (x i)) a = f (value x a) := by
  simp [value_apply]

lemma generators (a : Fin d → ℚ) : value (fun i => Pi.single i (1:ℚ)) a = a := by
  funext j
  simp [value_apply, Finset.sum_apply, Pi.single_apply]

/-- The usual syntax of a solution by a tuple of ambient variables. -/
def Holds (A : System Λ n) (M : Λ → Submodule ℚ V) (y : Fin n → V) : Prop :=
  ∃ x : Fin A.vars → V, (∀ i, value x (A.form i) ∈ mark M (A.label i)) ∧
    ∀ j, value x (A.out j) = y j

/-- The free vector space of variables represents all substitutions. -/
lemma holds_iff (A : System Λ n) (M : Λ → Submodule ℚ V) (y : Fin n → V) :
    Holds A M y ↔ ∃ f : (Fin A.vars → ℚ) →ₗ[ℚ] V,
      (∀ i, f (A.form i) ∈ mark M (A.label i)) ∧ ∀ j, f (A.out j) = y j := by
  constructor
  · rintro ⟨x,h,e⟩
    exact ⟨value x,h,e⟩
  rintro ⟨f,h,e⟩
  refine ⟨fun i => f (Pi.single i 1), ?_, ?_⟩
  · intro i
    rw [value_map, generators]
    exact h i
  intro j
  rw [value_map, generators]
  exact e j

namespace System
variable [DecidableEq Λ] (A : System Λ n)

/-- For a label, its marked forms plus the equations. For none, just
the equations. Masking with zeros keeps a common finite indexing type. -/
def allowed (l : Option Λ) (i : Fin A.rows) : Fin A.vars → ℚ :=
  if A.label i = none ∨ A.label i = l then A.form i else 0

def space (l : Option Λ) : Submodule ℚ (Fin A.vars → ℚ) :=
  Submodule.span ℚ (Set.range (A.allowed l))

abbrev Carrier := (Fin A.vars → ℚ) ⧸ A.space none
def marks (l : Λ) : Submodule ℚ A.Carrier :=
  Submodule.map (A.space none).mkQ (A.space (some l))

def point (j : Fin n) : A.Carrier := (A.space none).mkQ (A.out j)

lemma own (i : Fin A.rows) : A.form i ∈ A.space (A.label i) :=
  Submodule.subset_span ⟨i, by simp [allowed]⟩

lemma eq_le (l : Option Λ) : A.space none ≤ A.space l := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  by_cases h : A.label i = none
  · exact Submodule.subset_span ⟨i, by simp [allowed,h]⟩
  simp [allowed,h]

lemma mem_mark (l : Option Λ) (a : Fin A.vars → ℚ) :
    (A.space none).mkQ a ∈ mark A.marks l ↔ a ∈ A.space l := by
  cases l with
  | none =>
    rw [mark, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  | some s =>
    change a ∈ Submodule.comap (A.space none).mkQ
      (Submodule.map (A.space none).mkQ (A.space (some s))) ↔ _
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (A.eq_le _)]

lemma universal : Holds A A.marks A.point := by
  rw [holds_iff]
  exact ⟨(A.space none).mkQ, fun i => (A.mem_mark _ _).mpr (A.own i), fun _ => rfl⟩

lemma maps (M : Λ → Submodule ℚ V) (f : (Fin A.vars → ℚ) →ₗ[ℚ] V)
    (h : ∀ i, f (A.form i) ∈ mark M (A.label i)) (l : Option Λ) :
    A.space l ≤ Submodule.comap f (mark M l) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  change f (A.allowed l i) ∈ mark M l
  unfold allowed
  split
  · rename_i hi
    have hi' := h i
    rcases hi with e|e
    · rw [e,mark,Submodule.mem_bot] at hi'
      simp [hi']
    exact e ▸ hi'
  simp

/-- Every solution is the image of the universal output by a linear map
that respects every designated subspace. -/
theorem lift (M : Λ → Submodule ℚ V) (y : Fin n → V) (hy : Holds A M y) :
    ∃ f : A.Carrier →ₗ[ℚ] V, (∀ l, A.marks l ≤ Submodule.comap f (M l)) ∧
      ∀ j, f (A.point j) = y j := by
  obtain ⟨g,hg,he⟩ := (holds_iff A M y).mp hy
  have ker : A.space none ≤ LinearMap.ker g := by
    simpa [mark] using A.maps M g hg none
  refine ⟨(A.space none).liftQ g ker, ?_, fun j => he j⟩
  intro l x hx
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hx
  exact A.maps M g hg (some l) ha
end System

variable [DecidableEq Λ] (A B : System Λ n)

/-- One membership test suffices even for ambient spaces in larger universes. -/
theorem transfer (test : Holds B A.marks A.point) (M : Λ → Submodule ℚ V)
    (y : Fin n → V) (h : Holds A M y) : Holds B M y := by
  obtain ⟨f,hf,he⟩ := A.lift M y h
  obtain ⟨g,hg,hh⟩ := (holds_iff _ _ _).mp test
  rw [holds_iff]
  refine ⟨f.comp g, ?_, fun j => by rw [LinearMap.comp_apply, hh, he]⟩
  intro i
  have hi := hg i
  rw [LinearMap.comp_apply]
  cases e : B.label i with
  | none =>
    rw [e, mark, Submodule.mem_bot] at hi
    simp [hi,mark]
  | some l =>
    rw [e] at hi
    exact hf l hi

/-- It suffices to quantify over small spaces since the universal quotient
of a finite-dimensional rational vector space is itself small. -/
def Includes (A B : System Λ n) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (M : Λ → Submodule ℚ V)
    (y : Fin n → V), Holds A M y → Holds B M y

theorem inclusion_iff : Includes A B ↔ Holds B A.marks A.point :=
  ⟨fun h => h _ _ _ A.universal, fun h _ _ _ M y => transfer A B h M y⟩

#print axioms System.lift
#print axioms transfer
#print axioms inclusion_iff
end Graviterra.UniversalPP
