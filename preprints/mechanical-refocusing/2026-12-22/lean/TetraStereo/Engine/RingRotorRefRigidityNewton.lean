import TetraStereo.KernelOnly
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Real.Basic

/-! # Recovering an internal spectrum from traces with one known zero mode -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal


open MvPolynomial Finset

variable {σ : Type} [Fintype σ]

theorem elementary_equal (x y : σ → ℝ)
    (h : ∀ p : Fin (Fintype.card σ - 1), ∑ i, x i ^ (p.val+1) = ∑ i, y i ^ (p.val+1))
    (k : ℕ) (hk : k < Fintype.card σ) :
    eval x (esymm σ ℝ k) = eval y (esymm σ ℝ k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · simp [hz]
    apply mul_left_cancel₀ (show (k:ℝ) ≠ 0 by exact_mod_cast hz)
    rw [← map_natCast (eval x) k,← map_mul,mul_esymm_eq_sum,map_mul,map_sum,
      map_pow,map_neg,map_one]
    rw [map_natCast,← map_natCast (eval y) k,← map_mul,mul_esymm_eq_sum,map_mul,map_sum,
      map_pow,map_neg,map_one]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha,hlt⟩ := mem_filter.mp ha
    have hs := Finset.mem_antidiagonal.mp ha
    have eq : eval x (psum σ ℝ a.2) = eval y (psum σ ℝ a.2) := by
      have j := h ⟨a.2-1,by omega⟩
      simp only [psum,map_sum,map_pow,eval_X]
      simpa only [show a.2-1+1 = a.2 by omega] using j
    simp only [map_mul,map_pow,map_neg,map_one,eq,ih a.1 hlt (by omega)]

theorem shifted_product (x : σ → ℝ) (t : ℝ) :
    (∏ i, (t + x i)) = ∑ k ∈ range (Fintype.card σ + 1),
      eval x (esymm σ ℝ k) * t ^ (Fintype.card σ - k) := by
  have e := congrArg (Polynomial.eval₂RingHom (eval x) t)
    (MvPolynomial.prod_C_add_X_eq_sum_esymm ℝ σ)
  simp only [map_prod,map_add,map_sum,map_mul,map_pow,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X,Polynomial.eval₂_C,eval_X] at e
  exact e

theorem power_unique [DecidableEq σ] (x y : σ → ℝ) (hx : ∃ i, x i = 0)
    (hy : ∃ i, y i = 0)
    (h : ∀ p : Fin (Fintype.card σ - 1), ∑ i, x i ^ (p.val+1) = ∑ i, y i ^ (p.val+1)) :
    ∀ i, ∃ j, x i = y j := by
  have top (u : σ → ℝ) (hu : ∃ i, u i = 0) :
      eval u (esymm σ ℝ (Fintype.card σ)) = 0 := by
    obtain ⟨i,hi⟩ := hu
    rw [esymm,← Finset.card_univ,powersetCard_self,sum_singleton,map_prod]
    exact Finset.prod_eq_zero (mem_univ i) (by rw [eval_X,hi])
  intro i
  have prod : (∏ j, (-x i + y j)) = ∏ j, (-x i + x j) := by
    rw [shifted_product,shifted_product]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e := mem_range.mp hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with lt|rfl
    · rw [elementary_equal x y h k lt]
    · rw [top x hx,top y hy]
  rw [Finset.prod_eq_zero (f := fun j => -x i + x j) (mem_univ i) (show -x i + x i = 0 by simp)] at prod
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp prod
  exact ⟨j,by simpa using (neg_add_eq_zero.mp hj)⟩

assert_kernel_only elementary_equal
assert_kernel_only shifted_product
assert_kernel_only power_unique

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
