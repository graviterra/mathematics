import TetraStereo.Combinatorics.UniversalMolJointSheetsFold
import TetraStereo.Combinatorics.UniversalMolJointPack

/-!
# A concrete list implementation of the simultaneous decoding fold

Store the actual polynomial for every visited tag. Inserting a new
tag substitutes the previous scalar into all prior expressions.
For repeated tags the first occurrence takes precedence.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell HexagonCage.Runtime

variable {I J : Type}

structure Flat (I J : Type) where
  probe : Expr I
  terms : List (J × Line.Scalar)

def push (a : Flat I J) (j : J) (v : Expr I) (k : ℕ) (y : Line.Scalar) : Flat I J :=
  let x := Expr.var () - Expr.rat k * y
  ⟨a.probe + Expr.rat k * v,(j,y)::a.terms.map (liftPair x)⟩

variable [DecidableEq I] (xs : List I) (f : Formula I) (u : J → Expr I)

def flatten : List J → Flat I J
  | [] => ⟨0,[]⟩
  | j::js =>
    let a := flatten js
    let g := shadow xs f a.probe (u j)
    let k := index g
    push a j (u j) k (slope g k)

variable [DecidableEq J]

theorem flatten_probe (js : List J) :
    (flatten xs f u js).probe = (pack xs f u js).probe := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [flatten,pack,push,ih]

theorem flatten_lookup (js : List J) :
    lookup (flatten xs f u js).terms = (pack xs f u js).decode := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    funext i
    simp only [flatten,pack,push,flatten_probe,lookup,lookup_lift,ih,intercept]

omit [DecidableEq J] in
theorem flatten_length (js : List J) :
    (flatten xs f u js).terms.length = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [flatten,push,List.length_cons,List.length_map,ih]

assert_kernel_only flatten_probe
assert_kernel_only flatten_lookup
assert_kernel_only flatten_length
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
