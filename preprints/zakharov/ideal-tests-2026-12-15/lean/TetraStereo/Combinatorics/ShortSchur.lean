import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-!
# Large primes admitting a root

Schur's argument uses the arithmetic progression with step `M! * f(a)`.
The quotient by `f(a)` is one modulo every prime at most `M`.
-/

namespace Zakharov.Short
open Polynomial

theorem schur (f : Polynomial ℤ) (hf : 0 < f.natDegree) (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ ∃ a : ℤ, (p : ℤ) ∣ f.eval a := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, f.eval a ≠ 0 := by
    by_contra! he
    rw [Polynomial.zero_of_eval_zero f he, natDegree_zero] at hf
    exact lt_irrefl _ hf
  let step := f.eval a * (M.factorial : ℤ)
  have hs : step ≠ 0 := mul_ne_zero ha (Int.natCast_ne_zero.mpr M.factorial_ne_zero)
  have hi : Function.Injective (fun t : ℤ => a + step * t) := by
    intro u v huv
    exact mul_left_cancel₀ hs (add_left_cancel huv)
  obtain ⟨t,ht⟩ : ∃ t : ℤ, f.eval (a + step * t) ^ 2 ≠ f.eval a ^ 2 := by
    by_contra! he
    have heq : f ^ 2 = C (f.eval a ^ 2) := by
      apply eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective hi).mono
      rintro _ ⟨u,rfl⟩
      simpa only [Set.mem_setOf_eq, eval_pow, eval_C] using he u
    have hd := congrArg natDegree heq
    rw [natDegree_pow, natDegree_C] at hd
    omega
  obtain ⟨k,hk⟩ := sub_dvd_eval_sub (a + step * t) a f
  let q : ℤ := 1 + (M.factorial : ℤ) * t * k
  have hq : f.eval (a + step * t) = f.eval a * q := by
    rw [sub_eq_iff_eq_add.mp hk]
    dsimp [q, step]
    ring
  have hu : q.natAbs ≠ 1 := by
    intro hu
    apply ht
    rw [hq, mul_pow]
    rcases Int.natAbs_eq_natAbs_iff.mp (show q.natAbs = (1 : ℤ).natAbs from hu) with h|h <;>
      simp [h]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hu
  have hdq : (p : ℤ) ∣ q := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  refine ⟨p,hp,?_,a + step * t, hq.symm ▸ dvd_mul_of_dvd_right hdq _⟩
  by_contra! hle
  have hdM : (p : ℤ) ∣ (M.factorial : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)
  have h1 := dvd_sub hdq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdM t) k)
  apply hp.not_dvd_one
  apply Int.natCast_dvd_natCast.mp
  simpa [q] using h1

assert_kernel_only schur

end Zakharov.Short
