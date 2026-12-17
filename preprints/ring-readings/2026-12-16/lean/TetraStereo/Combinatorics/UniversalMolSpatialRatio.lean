import TetraStereo.Combinatorics.UniversalMeterRows

/-! # Rational maps with positive denominators inside polynomial queries

Substituting an atom coordinate does not add a scalar to the search.
Each reference to an input variable invokes the supplied metered reader.
One fixed straight-line expression template is charged at each other
syntax node. Repeated occurrences are included, even for shared terms.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open Universal Universal.Work HexagonCage.Runtime

structure Ratio (α : Type) where
  num : Expr α
  den : Expr α

namespace Ratio
variable {α β : Type}

def Gives (ρ : α → ℝ) (a : Ratio α) (x : ℝ) :=
  0 < a.den.eval ρ ∧ a.num.eval ρ = x * a.den.eval ρ

def add (a b : Ratio α) : Ratio α :=
  ⟨a.num*b.den + b.num*a.den,a.den*b.den⟩

def sub (a b : Ratio α) : Ratio α :=
  ⟨a.num*b.den - b.num*a.den,a.den*b.den⟩

def mul (a b : Ratio α) : Ratio α := ⟨a.num*b.num,a.den*b.den⟩

def test (op : Expr α → Expr α → Formula α) (a b : Ratio α) :=
  op (a.num * b.den) (b.num * a.den)

variable (get : β → Meter (Ratio α))

def expr : Expr β → Meter (Ratio α)
  | .var i => get i
  | .rat q => unitOp ⟨.rat q,1⟩
  | .add a b => (expr a).both (expr b) add
  | .sub a b => (expr a).both (expr b) sub
  | .mul a b => (expr a).both (expr b) mul

def lower : Formula β → Meter (Formula α)
  | .top => unitOp .top
  | .bot => unitOp .bot
  | .lt a b => (expr get a).both (expr get b) (test .lt)
  | .le a b => (expr get a).both (expr get b) (test .le)
  | .eq a b => (expr get a).both (expr get b) (test .eq)
  | .and a b => (lower a).both (lower b) Formula.and
  | .or a b => (lower a).both (lower b) Formula.or
  | .not a => (lower a).localOp Formula.not

variable {ρ : α → ℝ} {σ : β → ℝ}

theorem expr_out (h : ∀ i, Gives ρ (get i).out (σ i)) (e : Expr β) :
    Gives ρ (expr get e).out (e.eval σ) := by
  induction e with
  | var => exact h _
  | rat => simp [expr,unitOp,Gives]
  | add x y a b | sub x y a b | mul x y a b =>
    simp only [expr,Meter.both,add,sub,mul,Gives,Expr.eval,Expr.eval_add,Expr.eval_sub,
      Expr.eval_mul,a.2,b.2]
    exact ⟨mul_pos a.1 b.1,by ring⟩

theorem lower_iff (h : ∀ i, Gives ρ (get i).out (σ i)) (f : Formula β) :
    (lower get f).out.Holds ρ ↔ f.Holds σ := by
  induction f with
  | top | bot => exact Iff.rfl
  | and a b x y | or a b x y | not a x =>
    simp_all only [lower,Meter.both,Meter.localOp,Formula.Holds]
  | lt a b | le a b | eq a b =>
    obtain ⟨pa,ea⟩ := expr_out get h a
    obtain ⟨pb,eb⟩ := expr_out get h b
    have pos := mul_pos pa pb
    simp only [lower,Meter.both,test,Formula.Holds,Expr.eval_mul,ea,eb,mul_assoc,
      mul_comm ((expr get b).out.den.eval ρ) ((expr get a).out.den.eval ρ)]
    first | exact mul_lt_mul_iff_left₀ pos | exact mul_le_mul_iff_left₀ pos
          | exact mul_left_inj' pos.ne'

variable {k : ℕ}

theorem expr_steps (pos : 1 ≤ k) (le : ∀ i, (get i).steps ≤ k) (e : Expr β) :
    (expr get e).steps ≤ exprNodes e * k := by
  induction e with
  | var i => simpa only [expr,exprNodes,one_mul] using le i
  | rat => simpa only [expr,unitOp,exprNodes,one_mul] using pos
  | add x y a b | sub x y a b | mul x y a b =>
    simp only [expr,Meter.both,exprNodes,Nat.add_mul,one_mul]
    omega

theorem lower_steps (pos : 1 ≤ k) (le : ∀ i, (get i).steps ≤ k) (f : Formula β) :
    (lower get f).steps ≤ formulaNodes f * k := by
  induction f with
  | top | bot => simpa only [lower,unitOp,formulaNodes,one_mul] using pos
  | lt a b | le a b | eq a b =>
    have := expr_steps get pos le a
    have := expr_steps get pos le b
    simp only [lower,Meter.both,formulaNodes,Nat.add_mul,one_mul]
    omega
  | and a b x y | or a b x y | not a x =>
    simp only [lower,Meter.both,Meter.localOp,formulaNodes,Nat.add_mul,one_mul]
    omega

assert_kernel_only expr_out
assert_kernel_only lower_iff
assert_kernel_only lower_steps
end Ratio
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
