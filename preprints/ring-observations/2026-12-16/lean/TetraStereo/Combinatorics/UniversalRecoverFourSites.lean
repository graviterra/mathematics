import TetraStereo.Combinatorics.UniversalRecoverThree

/-! # The first distinguishing arity for one pair of damaged words -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic.AffineTest
open Finset Collision.Full

/-- Four equally spaced sites in a coset of the order-five subgroup.
The five possible steps include zero. -/
def four (w : ZMod 1470 → Bool) : ℕ :=
  ∑ i ∈ range 5, ∑ a ∈ range 1470,
    let d := 294*i
    if w a = w (↑(a+d)) ∧ w a = w (↑(a+2*d)) ∧ w a = w (↑(a+3*d)) then 1 else 0

private def fromWord (u : ℕ → Bool) : ℕ :=
  ∑ i ∈ range 5, ∑ a ∈ range 1470,
    let d := 294*i
    if u (a%1470) = u ((a+d)%1470) ∧ u (a%1470) = u ((a+2*d)%1470) ∧
      u (a%1470) = u ((a+3*d)%1470) then 1 else 0

private theorem fromWord_eq (u : ℕ → Bool) :
    four (Defect.register 1470 u) = fromWord u := by
  simp only [four,fromWord,Defect.register,ZMod.val_natCast]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem first_difference :
    (∀ f, Blind f → ∀ r s t,
      triple (Defect.register 1470 x) f r s t = triple (Defect.register 1470 y) f r s t) ∧
    four (Defect.register 1470 x) = 4518 ∧ four (Defect.register 1470 y) = 4590 := by
  refine ⟨three_iff.mp (same twelve), ?_, ?_⟩ <;> rw [fromWord_eq] <;> decide

assert_kernel_only first_difference
end Intrinsic.AffineTest
end TetraStereo.Combinatorics.Universal.Recover
