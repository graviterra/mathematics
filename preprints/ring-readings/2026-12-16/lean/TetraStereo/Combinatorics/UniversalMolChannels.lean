import TetraStereo.Combinatorics.UniversalMolContrast
import TetraStereo.Combinatorics.UniversalPotentialMeterRename
import TetraStereo.Combinatorics.UniversalMeterStereo

/-! # Numeric, sign and Boolean observations on a common pose -/
namespace TetraStereo.Combinatorics.UniversalStereo.Identify
open HexagonStrip Universal UniversalCarbon Universal.Work HexagonCage.Runtime

variable {I : Type}

inductive Channel (I : Type) where
  | number (e : Expr (Coord I))
  | sign (e : Expr (Coord I))
  | truth (f : Formula (Coord I))

/-- Zero is a third outcome. A planar frame cannot be silently
classified with either orientation. -/
def SameSign (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

def Channel.Same (p q : I → V) : Channel I → Prop
  | .number e => e.eval (encode p) = e.eval (encode q)
  | .sign e => SameSign (e.eval (encode p)) (e.eval (encode q))
  | .truth f => f.Holds (encode p) ↔ f.Holds (encode q)

def Agree (cs : List (Channel I)) (p q : I → V) := ∀ c ∈ cs, c.Same p q

def square (i j : I) : Channel I := .number (sqExpr (minus (position i) (position j)))

def determinant (f : Fin 4 → I) : Expr (Coord I) :=
  let edge := fun k => minus (position (f k)) (position (f 3))
  detExpr (edge 0) (edge 1) (edge 2)

def relative (f g : Fin 4 → I) : Channel I := .sign (determinant f * determinant g)

def test (c : Constraint I) : Channel I := .truth (c.compile position)

theorem square_iff (i j : I) (p q : I → V) :
    (square i j).Same p q ↔ ‖p i-p j‖^2 = ‖q i-q j‖^2 := by
  simp only [square,Channel.Same,eval_sqExpr,realize_minus]
  rfl

theorem determinant_eval (f : Fin 4 → I) (p : I → V) :
    (determinant f).eval (encode p) = Contrast.vol (p ∘ f) := by
  simp only [determinant,eval_detExpr,realize_minus]
  rfl

theorem relative_iff (f g : Fin 4 → I) (p q : I → V) :
    (relative f g).Same p q ↔
      SameSign (Contrast.vol (p ∘ f) * Contrast.vol (p ∘ g))
        (Contrast.vol (q ∘ f) * Contrast.vol (q ∘ g)) := by
  simp only [relative,Channel.Same,Expr.eval,determinant_eval]

theorem test_iff (c : Constraint I) (p q : I → V) :
    (test c).Same p q ↔ (c.Holds p ↔ c.Holds q) := by
  simp only [test,Channel.Same,Constraint.compile_iff]
  change (c.Holds (decode (encode p)) ↔ c.Holds (decode (encode q))) ↔ _
  rw [decode_encode,decode_encode]

abbrev Twin (I : Type) := Coord I ⊕ Coord I

def iffF {α : Type} (a b : Formula α) : Formula α :=
  .and (.or a.not b) (.or b.not a)

theorem iffF_iff {α : Type} (a b : Formula α) (x : α → ℝ) :
    (iffF a b).Holds x ↔ (a.Holds x ↔ b.Holds x) := by
  simp only [iffF,Formula.Holds]
  tauto

def agreeM : Channel I → Meter (Formula (Twin I))
  | .number e => (renameEM Sum.inl e).both (renameEM Sum.inr e) Formula.eq
  | .sign e => (renameEM Sum.inl e).both (renameEM Sum.inr e) fun a b =>
      .and (iffF (.lt 0 a) (.lt 0 b)) (iffF (.lt a 0) (.lt b 0))
  | .truth f => (renameFM Sum.inl f).both (renameFM Sum.inr f) iffF

def price : Channel I → ℕ
  | .number e | .sign e => exprNodes e + exprNodes e + 1
  | .truth f => formulaNodes f + formulaNodes f + 1

theorem agreeM_steps (c : Channel I) : (agreeM c).steps = price c := by
  cases c <;> simp only [price,agreeM,Meter.both,renameEM_steps,renameFM_steps]

theorem agreeM_iff (c : Channel I) (x : Twin I → ℝ) :
    (agreeM c).out.Holds x ↔ c.Same (decode (x ∘ Sum.inl)) (decode (x ∘ Sum.inr)) := by
  have e (ρ : Coord I → ℝ) : encode (decode ρ) = ρ := by funext i; cases i; rfl
  have zero : (0 : Expr (Twin I)).eval x = 0 := by simp
  cases c with
  | number a => simp only [agreeM,Meter.both,renameEM_out,Formula.Holds,
      Expr.eval_rename,Channel.Same,e]
  | sign a =>
    rw [agreeM,Meter.both,Formula.Holds,iffF_iff,iffF_iff]
    simp only [renameEM_out,Formula.Holds,Expr.eval_rename,Channel.Same,SameSign,e,zero]
  | truth a =>
    simp only [agreeM,Meter.both,renameFM_out,iffF_iff,Formula.holds_rename,Channel.Same,e]

assert_kernel_only square_iff
assert_kernel_only determinant_eval
assert_kernel_only relative_iff
assert_kernel_only test_iff
assert_kernel_only agreeM_steps
assert_kernel_only agreeM_iff
end TetraStereo.Combinatorics.UniversalStereo.Identify
