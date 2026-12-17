import TetraStereo.Combinatorics.UniversalMolOrbitStackLift
import TetraStereo.Combinatorics.UniversalMolOrbitPrime
import Mathlib.Data.Nat.Sqrt

/-! # Choosing an integer height without evaluating any real radicals

Scale each square root by `4(n+1)`, take its integer part, sum the
integers and round once. The discarded parts together contribute less
than one quarter of a unit. This works for every list of natural inputs,
including the empty list, without a primality or distinctness assumption.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Stack
open OrbitRadical

variable {n : ℕ}

def roundScale (n : ℕ) := 4 * (n+1)

def floorTotal (p : Fin n → ℕ) : ℕ :=
  ∑ i, Nat.sqrt (roundScale n ^ 2 * p i)

def roundHeight (p : Fin n → ℕ) : ℕ :=
  (floorTotal p + 2*(n+1)) / roundScale n

theorem z_up_sum (r : Fin n → ℝ) : z r (up n) (Fin.last n) = ∑ i, r i := by
  have eq := (Fin.sum_univ_succ (z r (up n))).symm.trans
    (Fin.sum_univ_castSucc (z r (up n)))
  simp only [z_zero,z_succ,step,up,Bool.false_eq_true,if_false,zero_add,
    Finset.sum_add_distrib] at eq
  exact (add_left_cancel eq).symm

private theorem floor_bounds (a : ℕ) :
    (Nat.sqrt a : ℝ) ≤ Real.sqrt (a:ℝ) ∧ Real.sqrt (a:ℝ) ≤ (Nat.sqrt a : ℝ)+1 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' a
  apply (Real.sqrt_le_left (by positivity)).mpr
  exact_mod_cast (Nat.lt_succ_sqrt' a).le

theorem floorTotal_bounds (p : Fin n → ℕ) :
    (floorTotal p : ℝ) ≤ (roundScale n : ℝ)*z (primeRoots p) (up n) (Fin.last n) ∧
    (roundScale n : ℝ)*z (primeRoots p) (up n) (Fin.last n) ≤ (floorTotal p : ℝ) + n := by
  have h (i : Fin n) := floor_bounds (roundScale n ^ 2 * p i)
  simp only [Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _)] at h
  rw [z_up_sum,Finset.mul_sum,floorTotal,Nat.cast_sum]
  refine ⟨Finset.sum_le_sum (fun i _ => (h i).1),?_⟩
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
  simpa [Finset.sum_add_distrib,primeRoots] using upper

theorem roundHeight_error (p : Fin n → ℕ) :
    |(roundHeight p : ℝ) - z (primeRoots p) (up n) (Fin.last n)| < 3/4 := by
  have pos : 0 < roundScale n := by unfold roundScale; omega
  have low : roundHeight p * roundScale n ≤ floorTotal p + 2*(n+1) :=
    Nat.div_mul_le_self _ _
  have high : floorTotal p + 2*(n+1) < (roundHeight p+1) * roundScale n :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have lo : (roundHeight p : ℝ) * roundScale n ≤ (floorTotal p : ℝ) + 2*(n+1:ℝ) := by
    exact_mod_cast low
  have hi : (floorTotal p : ℝ) + 2*(n+1:ℝ) < ((roundHeight p : ℝ)+1) * roundScale n := by
    exact_mod_cast high
  obtain ⟨a,b⟩ := floorTotal_bounds p
  have mag : 0 < (roundScale n : ℝ) := Nat.cast_pos.mpr pos
  rw [abs_lt]
  constructor <;> apply (mul_lt_mul_iff_right₀ mag).mp <;>
    simp only [roundScale,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at lo hi a b ⊢ <;>
    linarith only [lo,hi,a,b,Nat.cast_nonneg (α := ℝ) n]

theorem roundHeight_lt_one (p : Fin n → ℕ) :
    |(roundHeight p : ℝ) - z (primeRoots p) (up n) (Fin.last n)| < 1 :=
  (roundHeight_error p).trans (by norm_num)

def firstTen : Fin 10 → ℕ := ![2,3,5,7,11,13,17,19,23,29]

theorem firstTen_round : floorTotal firstTen = 1474 ∧ roundHeight firstTen = 34 := by
  decide +kernel

theorem firstTen_free : Free (primeRoots firstTen) := by
  have hp : ∀ i, (firstTen i).Prime := by decide +kernel
  have inj : ∀ i j, firstTen i = firstTen j → i = j := by decide +kernel
  exact ⟨primeRoots_pos firstTen hp,primeRoots_base firstTen,
    prime_flips firstTen hp (fun {i j} => inj i j)⟩

assert_kernel_only z_up_sum
assert_kernel_only floorTotal_bounds
assert_kernel_only roundHeight_error
assert_kernel_only roundHeight_lt_one
assert_kernel_only firstTen_round
assert_kernel_only firstTen_free
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Stack
