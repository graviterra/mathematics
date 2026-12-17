import TetraStereo.Combinatorics.PhasePeak
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Positive average for a finite collection of torus characters

Take k short frequency vectors independently and balance them with one long
frequency vector. In the finite-group average each balanced tuple contributes
one. Other tuples contribute zero or one under the bounded relation test.
-/
namespace Zakharov.Phase

open Finset

variable {ι G : Type} [Fintype ι] [Fintype G] [AddGroup G]

noncomputable def mode (x : ι → ℂ) (a b : ι → ℕ) : ℂ :=
  (∏ i, x i ^ a i) * ∏ i, ((x i)⁻¹) ^ b i

theorem mode_mul (x y : ι → ℂ) (a b : ι → ℕ) :
    mode (fun i => x i * y i) a b = mode x a b * mode y a b := by
  simp only [mode, mul_pow, mul_inv, prod_mul_distrib]
  ac_rfl

theorem mode_div (x y : ι → ℂ) (a b : ι → ℕ) :
    mode (fun i => x i / y i) a b = mode x a b / mode y a b := by
  simp only [mode, div_eq_mul_inv, mul_pow, mul_inv, inv_inv, prod_mul_distrib,
    inv_pow, prod_inv_distrib]
  ring

theorem balanced (x : ι → ℂ) (h : ∀ i, x i ≠ 0) (a : ι → ℕ) : mode x a a = 1 := by
  simp only [mode, inv_pow, prod_inv_distrib]
  exact mul_inv_cancel₀ (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i))

def Respects (χ : G → ι → ℂ) (z : ι → ℂ) (L : ℕ) : Prop :=
  ∀ a b : ι → ℕ, (∀ i, a i ≤ L) → (∀ i, b i ≤ L) →
    (∀ g, mode (χ g) a b = 1) → mode z a b = 1

theorem orthogonal (χ : G → ι → ℂ) (z : ι → ℂ)
    (ha : ∀ g t i, χ (g+t) i = χ g i * χ t i)
    {a b : ι → ℕ} (hint : (∀ g, mode (χ g) a b = 1) → mode z a b = 1) :
    0 ≤ (∑ g, mode (fun i => χ g i / z i) a b).re := by
  by_cases h : ∀ g, mode (χ g) a b = 1
  · simp [mode_div, h, hint h]
  push_neg at h
  obtain ⟨t,ht⟩ := h
  let F (g : G) := mode (fun i => χ g i / z i) a b
  have e : (∑ g, F g) * mode (χ t) a b = ∑ g, F g := by
    rw [sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight t) F)
    apply sum_congr rfl
    intro g _
    change F g * _ = F (g+t)
    have q : (fun i => χ (g+t) i / z i) = fun i => χ g i / z i * χ t i := by
      funext i
      rw [ha, mul_div_right_comm]
    unfold F
    rw [q, mode_mul]
  have hz := mul_eq_zero.mp (show (∑ g, F g) * (mode (χ t) a b - 1) = 0 by
    rw [mul_sub, mul_one, e, sub_self])
  change 0 ≤ (∑ g, F g).re
  rw [hz.resolve_right (sub_ne_zero.mpr ht), Complex.zero_re]

open scoped Classical

def frequency {m k : ℕ} (u : Fin k → ι → Fin m) (i : ι) := ∑ j, (u j i).val

omit [Fintype ι] in
theorem frequency_le {m k : ℕ} (u : Fin k → ι → Fin m) (i : ι) :
    frequency u i ≤ k*m := by
  exact le_trans (sum_le_sum fun j _ => (u j i).isLt.le) (by simp)

theorem expand (m k : ℕ) (x : ι → ℂ) :
    (∏ i, ∑ j : Fin m, (x i)^j.val)^k * (∏ i, ∑ j : Fin (k*m+1), ((x i)⁻¹)^j.val) =
      ∑ u : Fin k → ι → Fin m, ∑ v : ι → Fin (k*m+1),
        mode x (frequency u) (fun i => (v i).val) := by
  rw [Fintype.prod_sum, Fintype.prod_sum]
  rw [← Fin.prod_const, Fintype.prod_sum, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum, prod_comm]
  simp only [mode, frequency, prod_pow_eq_pow_sum]

theorem lower (m k : ℕ) (χ : G → ι → ℂ) (z : ι → ℂ)
    (ha : ∀ g t i, χ (g+t) i = χ g i * χ t i)
    (hz : ∀ i, z i ≠ 0) (hx : ∀ g i, χ g i ≠ 0)
    (h : Respects χ z (k*m)) :
    Fintype.card G * ((m:ℝ)^Fintype.card ι)^k ≤
      (∑ g, (∏ i, ∑ j : Fin m, (χ g i / z i)^j.val)^k *
          ∏ i, ∑ j : Fin (k*m+1), ((χ g i / z i)⁻¹)^j.val).re := by
  simp_rw [expand]
  rw [sum_comm, Complex.re_sum]
  have card : (Fintype.card G : ℝ) * ((m:ℝ)^Fintype.card ι)^k =
      ∑ _ : Fin k → ι → Fin m, (Fintype.card G:ℝ) := by
    simp [mul_comm]
  rw [card]
  apply sum_le_sum
  intro u _
  rw [sum_comm, Complex.re_sum]
  let v : ι → Fin (k*m+1) := fun i => ⟨frequency u i,Nat.lt_succ_of_le (frequency_le u i)⟩
  apply le_trans _ (single_le_sum (f := fun t : ι → Fin (k*m+1) =>
    (∑ g, mode (fun i => χ g i / z i) (frequency u) (fun i => (t i).val)).re)
    (fun t _ => orthogonal χ z ha (h _ _ (frequency_le u) (fun i => Nat.le_of_lt_succ (t i).isLt)))
    (mem_univ v))
  change _ ≤ (∑ g, mode (fun i => χ g i / z i) (frequency u) (frequency u)).re
  have b (g : G) := balanced (fun i => χ g i / z i)
    (fun i => div_ne_zero (hx g i) (hz i)) (frequency u)
  simp [b]

/-- A uniform bound on a separating frequency. It is independent of the
order of the finite group and of the chosen unitary characters. -/
theorem separate [Nonempty ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ L : ℕ, ∀ {A : Type} [Fintype A] [AddGroup A] (χ : A → ι → ℂ),
      (∀ g t i, χ (g+t) i = χ g i * χ t i) → (∀ g i, ‖χ g i‖ = 1) →
      (∀ g, ¬ ∀ i, ‖χ g i / z i - 1‖ < δ) →
      ∃ a b : ι → Fin (L+1), (∀ g, mode (χ g) (fun i => a i) (fun i => b i) = 1) ∧
        mode z (fun i => a i) (fun i => b i) ≠ 1 := by
  obtain ⟨m,k,_,bound⟩ := away (ι := ι) hd
  refine ⟨k*m, ?_⟩
  intro A _ _ χ ha hx far
  by_contra! h
  have hh : Respects χ z (k*m) := by
    intro a b ua ub he
    exact h (fun i => ⟨a i,Nat.lt_succ_of_le (ua i)⟩)
      (fun i => ⟨b i,Nat.lt_succ_of_le (ub i)⟩) he
  let F (g : A) := peak m k (fun i => χ g i / z i)
  have small (g : A) : (F g).re < ((m:ℝ)^Fintype.card ι)^k := by
    apply lt_of_le_of_lt (Complex.re_le_norm _)
    apply bound
    · intro i
      rw [norm_div, hx, hz, div_one]
    · have t := far g
      push_neg at t
      exact t
  have hs := sum_lt_sum_of_nonempty (univ_nonempty (α := A)) (fun g _ => small g)
  rw [← Complex.re_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  exact not_lt_of_ge (lower m k χ z ha
    (fun i => norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))
    (fun g i => norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)) hh) hs

assert_kernel_only separate
assert_kernel_only lower
assert_kernel_only orthogonal
assert_kernel_only expand
end Zakharov.Phase
