import TetraStereo.Combinatorics.UniversalCellAlgebraicRankQuery

/-!
# Fast paths for linear and repeated scalar codes

A valid code with coefficients [a,b] and nonzero slope has the rational
value −a/b. The test only recognizes this written shape. Soundness uses
the caller's validity proof, which also rules out a bad root index.
Equality compares both the written coefficient lists and root indices.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal.Cell Polynomial

def linear (c : RootCode) : Option ℚ :=
  match c.1 with
  | [a,b] => if b = 0 then none else some (-a/b)
  | _ => none

theorem linear_spec {c : RootCode} {t : ℝ} {q : ℚ}
    (h : Represents c t) (ok : linear c = some q) : t = (q : ℝ) := by
  have eq := ((mem_realRoots _ _).mp h.1).2
  unfold linear at ok
  split at ok
  · rename_i a b he
    split at ok
    · contradiction
    rename_i ne
    rw [he] at eq
    simp [readCoeffs] at eq
    rw [← Option.some.inj ok]
    push_cast
    rw [eq_div_iff (by exact_mod_cast ne : (b : ℝ) ≠ 0)]
    linarith
  contradiction

def zeroCode : RootCode := ([0,1],0)

theorem zeroCode_spec : Represents zeroCode 0 := by
  have roots : realRoots [0,1] = {0} := by
    ext t
    simp [mem_realRoots,readCoeffs]
  simp [Represents,zeroCode,rootRank,roots]

@[simp] theorem linear_zeroCode : linear zeroCode = some 0 := by
  simp [linear,zeroCode]

def same (c d : RootCode) : Bool := decide (c = d)

@[simp] theorem same_iff (c d : RootCode) : same c d = true ↔ c = d := by
  simp [same]

#guard linear ([7,-2],0) == some (7/2)
#guard linear ([1,0],0) == none
#guard linear ([1,2,0],0) == none
#guard linear zeroCode == some 0
#guard !(same ([0,1],0) ([0,1],1))
#guard !(same ([0,1],0) ([0,2],0))

assert_kernel_only linear_spec
assert_kernel_only zeroCode_spec
assert_kernel_only linear_zeroCode
assert_kernel_only same_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
