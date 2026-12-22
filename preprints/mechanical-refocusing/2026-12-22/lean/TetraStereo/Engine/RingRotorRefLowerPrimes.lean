import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCloud
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# A finite schedule that isolates one oscillator at each lag

Give coordinate i a distinct odd prime pᵢ. Its frequency is the product of
all the other primes. At lag 2π/pᵢ, all other coordinates complete an
integer number of turns while coordinate i misses even a half-turn grid.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation

variable {n : ℕ}

/-- Positive frequencies and lags, with exactly one active coordinate per lag. -/
structure Isolates (k t : Fin n → ℝ) : Prop where
  frequency : ∀ i, 0 < k i
  lag : ∀ i, 0 < t i
  active : ∀ i, Real.sin (k i * t i) ≠ 0
  returns : ∀ i j, i ≠ j → Real.cos (k j * t i) = 1

def oddPrime (i : Fin n) : ℕ := Nat.nth Nat.Prime (i.val + 1)

theorem prime (i : Fin n) : Nat.Prime (oddPrime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

theorem large (i : Fin n) : 2 < oddPrime i := by
  simpa only [Nat.nth_prime_zero_eq_two] using
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos i.val)

theorem distinct : Function.Injective (oddPrime (n := n)) := by
  intro i j h
  exact Fin.ext (Nat.succ.inj ((Nat.nth_strictMono Nat.infinite_setOf_prime).injective h))

def product (i : Fin n) : ℕ := ∏ j ∈ Finset.univ.erase i, oddPrime j

def frequency (i : Fin n) : ℝ := product i

def lag (i : Fin n) : ℝ := 2 * Real.pi / oddPrime i

theorem prime_excluded (i : Fin n) : ¬oddPrime i ∣ 2 * product i := by
  intro h
  rcases (prime i).dvd_mul.mp h with hd|hd
  · exact (large i).not_ge (Nat.le_of_dvd (by decide) hd)
  · apply (prime i).prime.not_dvd_finset_prod _ hd
    intro j hj he
    exact (Finset.mem_erase.mp hj).1
      (distinct ((Nat.prime_dvd_prime_iff_eq (prime i) (prime j)).mp he).symm)

theorem active (i : Fin n) : Real.sin (frequency i * lag i) ≠ 0 := by
  intro hs
  obtain ⟨z,hz⟩ := Real.sin_eq_zero_iff.mp hs
  have hp : (oddPrime i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (prime i).ne_zero
  unfold frequency lag at hz
  have he : ((oddPrime i : ℝ) * z) * Real.pi = (2 * (product i : ℝ)) * Real.pi := by
    rw [mul_assoc,hz]
    field_simp
  have he' : (oddPrime i : ℤ) * z = ((2 * product i : ℕ) : ℤ) := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero he
  apply prime_excluded i
  exact_mod_cast (show (oddPrime i : ℤ) ∣ ((2 * product i : ℕ) : ℤ) from ⟨z,he'.symm⟩)

theorem returns (i j : Fin n) (hij : i ≠ j) : Real.cos (frequency j * lag i) = 1 := by
  have hd : oddPrime i ∣ product j :=
    Finset.dvd_prod_of_mem oddPrime (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩)
  obtain ⟨m,hm⟩ := hd
  have hp : (oddPrime i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (prime i).ne_zero
  have he : frequency j * lag i = m * (2 * Real.pi) := by
    rw [frequency,lag,hm,Nat.cast_mul]
    field_simp
  rw [he,Real.cos_nat_mul_two_pi]

theorem prime_schedule (n : ℕ) : Isolates (frequency (n := n)) lag := by
  refine ⟨fun i => ?_,fun i => ?_,active,returns⟩
  · exact Nat.cast_pos.mpr (Finset.prod_pos fun j _ => (prime j).pos)
  · exact div_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (prime i).pos)

assert_kernel_only prime
assert_kernel_only large
assert_kernel_only distinct
assert_kernel_only prime_excluded
assert_kernel_only active
assert_kernel_only returns
assert_kernel_only prime_schedule

end TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation
end
