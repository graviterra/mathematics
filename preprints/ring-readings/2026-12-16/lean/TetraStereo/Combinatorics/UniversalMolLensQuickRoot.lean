import TetraStereo.Combinatorics.UniversalMolOrbitStackRoundMeter
import Mathlib.Data.Rat.Sqrt

/-!
# Certifying an exact rational square by one integer square root

The arithmetic model charges a numerator and denominator lookup,
integer arithmetic, the recursive root, division and verification.
The test also rejects every negative rational.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens

open HexagonStrip HexagonCage.Runtime


def rootInput (s : ℚ) := s.num.natAbs * s.den

def candidateM (s : ℚ) : Meter ℚ :=
  let a := (unitOp s.num).localOp Int.natAbs
  let d := unitOp s.den
  (a.both d (· * ·)).next fun m =>
    (Hinge.Stack.rootM m).localOp fun k => (k:ℚ) / s.den

def exactRootM (s : ℚ) : Meter (Option ℚ) :=
  (candidateM s).next fun w =>
    (unitOp (w*w)).localOp fun a => if a = s then some w else none

theorem candidateM_out (s : ℚ) :
    (candidateM s).out = (Nat.sqrt (rootInput s) : ℚ) / s.den := by
  simp only [candidateM,Meter.next,Meter.both,Meter.localOp,unitOp,Hinge.Stack.rootM_out,rootInput]

theorem candidate_square (q : ℚ) : (candidateM (q*q)).out = |q| := by
  rw [candidateM_out,rootInput,Rat.mul_self_num,Rat.mul_self_den,Int.natAbs_mul,
      show q.num.natAbs*q.num.natAbs*(q.den*q.den) =
        (q.num.natAbs*q.den)*(q.num.natAbs*q.den) by ring,Nat.sqrt_eq]
  push_cast
  have z : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have eq : |q| = |(q.num : ℚ)| / q.den := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div,abs_of_nonneg (show (0:ℚ) ≤ (q.den:ℚ) from Nat.cast_nonneg _)]
  rw [eq]
  field_simp
  rw [Nat.cast_natAbs,Int.cast_abs]

theorem exactRootM_sound (s w : ℚ) (hit : (exactRootM s).out = some w) : w^2 = s := by
  simp only [exactRootM,Meter.next,Meter.localOp,unitOp] at hit
  split at hit
  · cases hit
    rwa [sq]
  contradiction

theorem exactRootM_complete (q : ℚ) : (exactRootM (q^2)).out = some |q| := by
  simp only [exactRootM,Meter.next,Meter.localOp,unitOp,sq,candidate_square,abs_mul_abs_self,
    if_true]

def rootCost (s : ℚ) := 6*(Nat.log 4 (rootInput s)+1)+10

theorem exactRootM_steps (s : ℚ) : (exactRootM s).steps ≤ rootCost s := by
  have le := Hinge.Stack.rootM_steps (a := rootInput s) (k := Nat.log 4 (rootInput s)+1)
    (Nat.lt_pow_succ_log_self (by decide) _)
  simp only [exactRootM,candidateM,Meter.next,Meter.localOp,Meter.both,unitOp,rootCost,rootInput]
  unfold rootInput at le
  omega

assert_kernel_only candidateM_out
assert_kernel_only candidate_square
assert_kernel_only exactRootM_sound
assert_kernel_only exactRootM_complete
assert_kernel_only exactRootM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens
