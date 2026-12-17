import TetraStereo.Combinatorics.UniversalMolOrbitStackRound
import TetraStereo.Combinatorics.HexagonRuntimeMeter
import Mathlib.Data.Nat.Log

/-! # Integer arithmetic cost of the height selector

The model counts indexed reads and arithmetic on unbounded integers
(including Euclidean division) at unit cost. Integer square root is
implemented by stripping two binary digits per recursion. This counts
arithmetic and control operations, not bit complexity. Inputs are the
given indexed natural values. No prime generation is included.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Stack
open HexagonCage.Runtime
variable {n : ℕ}

/-- A zero test ends the recursion. Each positive level charges the
zero test, division by four, doubling the partial root, increment,
squaring and a comparison selecting the final digit. -/
def rootM (a : ℕ) : Meter ℕ :=
  if h : a = 0 then unitOp 0
  else
    let tail := rootM (a/4)
    let d := 2 * tail.out
    let y := d + 1
    ⟨if y*y ≤ a then y else d, tail.steps + 6⟩
termination_by a
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem digit (a t : ℕ) (ht : t = Nat.sqrt (a/4)) :
    (if (2*t+1)*(2*t+1) ≤ a then 2*t+1 else 2*t) = Nat.sqrt a := by
  have lo : t^2 ≤ a/4 := ht.symm ▸ Nat.sqrt_le' (a/4)
  have hi : a/4 < (t+1)^2 := ht.symm ▸ Nat.lt_succ_sqrt' (a/4)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)] at lo
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)] at hi
  have lower : 2*t ≤ Nat.sqrt a := Nat.le_sqrt'.mpr (by nlinarith)
  have upper : Nat.sqrt a < 2*t+2 := Nat.sqrt_lt'.mpr (by nlinarith)
  split
  · rename_i h
    have := Nat.le_sqrt.mpr h
    omega
  rename_i h
  have := Nat.sqrt_lt.mpr (lt_of_not_ge h)
  omega

theorem rootM_out (a : ℕ) : (rootM a).out = Nat.sqrt a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [rootM]
    split
    · subst a
      rfl
    exact digit a _ (ih (a/4) (Nat.div_lt_self (by omega) (by decide)))

theorem rootM_steps {a k : ℕ} (small : a < 4^k) :
    (rootM a).steps ≤ 6*k+1 := by
  induction k generalizing a with
  | zero =>
    have z : a = 0 := by simpa using small
    rw [z,rootM]
    decide
  | succ k ih =>
    rw [rootM]
    split
    · change 1 ≤ _
      omega
    have r := ih (a := a/4) ((Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by simpa only [pow_succ] using small))
    change (rootM (a/4)).steps + 6 ≤ _
    omega

/-- One traversal. Charge both the accumulator update and the cell
advance, then the terminal test. The indexed read, multiply and call
are charged by each body. -/
def rootsM (p : Fin n → ℕ) (b2 : ℕ) : Meter ℕ :=
  let body := fun i => ((unitOp (p i)).localOp (b2 * ·)).next rootM
  ⟨∑ i, (body i).out, 1 + ∑ i, ((body i).steps + 2)⟩

def roundHeightM (p : Fin n → ℕ) : Meter ℕ :=
  (unitOp (n+1)).next fun w =>
    (unitOp (4*w)).next fun b =>
      (unitOp (b*b)).next fun b2 =>
        ((rootsM p b2).both (unitOp (2*w)) (·+·)).localOp (·/b)

theorem roundHeightM_out (p : Fin n → ℕ) : (roundHeightM p).out = roundHeight p := by
  simp only [roundHeightM,rootsM,unitOp,Meter.next,Meter.localOp,Meter.both,
    roundHeight,floorTotal,roundScale,pow_two,rootM_out]

theorem roundHeightM_cost (p : Fin n → ℕ) :
    (roundHeightM p).steps =
      10 + ∑ i, ((rootM (roundScale n ^ 2 * p i)).steps + 5) := by
  simp only [roundHeightM,rootsM,unitOp,Meter.next,Meter.localOp,Meter.both,roundScale,pow_two]
  have e (a : ℕ) : 1+1+a+1+2 = a + 5 := by omega
  simp only [e]
  omega

theorem roundHeightM_steps (p : Fin n → ℕ) (k : ℕ)
    (small : ∀ i, roundScale n ^ 2 * p i < 4^k) :
    (roundHeightM p).steps ≤ 10 + n*(6*k+6) := by
  rw [roundHeightM_cost]
  apply Nat.add_le_add_left
  have h (i : Fin n) : (rootM (roundScale n ^ 2 * p i)).steps + 5 ≤ 6*k+6 := by
    have := rootM_steps (small i)
    omega
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem roundHeightM_log (p : Fin n → ℕ) (m : ℕ) (bound : ∀ i, p i ≤ m) :
    (roundHeightM p).steps ≤ 10 + n*(6*(Nat.log 4 (roundScale n ^ 2 * m)+1)+6) := by
  apply roundHeightM_steps
  intro i
  exact (Nat.mul_le_mul_left _ (bound i)).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)

theorem firstTen_cost : (roundHeightM firstTen).steps ≤ 550 :=
  roundHeightM_steps firstTen 8 (by decide +kernel)

assert_kernel_only rootM_out
assert_kernel_only rootM_steps
assert_kernel_only roundHeightM_out
assert_kernel_only roundHeightM_cost
assert_kernel_only roundHeightM_steps
assert_kernel_only roundHeightM_log
assert_kernel_only firstTen_cost
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Stack
