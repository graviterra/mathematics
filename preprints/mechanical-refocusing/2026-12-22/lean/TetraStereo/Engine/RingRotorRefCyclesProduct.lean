import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportProducts

/-!
# Extracting the two equations from a polarized measurement
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended


variable {m : ℕ} {w : Fin (m+2) → ℝ}

theorem raw_product (a : ∀ i, Clock.Wave (w i)) (h : ℝ) (i j : Fin (m+2))
    (σ : Equiv.Perm (Fin (m+2))) (hi : σ 0 = i) (hj : σ (Fin.succ 0) = j)
    (raw : ∀ c : ℝ → ℝ, c = (a j).C ∨ c = (a j).S →
      (∫ t in (0:ℝ)..h, (a i).S (h-t) * c t * ∏ k : Fin m, (a (σ k.succ.succ)).C t) = 0) :
    (a i).C h * integralMode w a h {i} = (a i).S h * integralMode w a h ∅ ∧
    (a i).C h * integralMode w a h {i,j} = (a i).S h * integralMode w a h {j} := by
  have ne : i ≠ j := by rw [← hi,← hj]; exact σ.injective.ne (Fin.succ_ne_zero _).symm
  have mul (I : Finset (Fin (m+2))) (s : I ⊆ {i,j}) (t : ℝ) :
      products a I t = term a I i t * (term a I j t * ∏ k : Fin m, (a (σ k.succ.succ)).C t) := by
    rw [products,← Equiv.prod_comp σ (fun l => term a I l t),Fin.prod_univ_succ,
      Fin.prod_univ_succ,hi,hj]
    congr 2
    apply Finset.prod_congr rfl
    intro k _
    have e : σ k.succ.succ ∉ I := by
      intro he
      have w := s he
      rw [← hi,← hj] at w
      simp at w
      exact Fin.succ_ne_zero k (Fin.succ_injective _ w)
    exact if_neg e
  have rule (I J : Finset (Fin (m+2))) (c : ℝ → ℝ) (hc : c = (a j).C ∨ c = (a j).S)
      (p : ∀ t, products a I t = (a i).C t * (c t * ∏ k : Fin m, (a (σ k.succ.succ)).C t))
      (q : ∀ t, products a J t = (a i).S t * (c t * ∏ k : Fin m, (a (σ k.succ.succ)).C t)) :
      (a i).C h * integralMode w a h J = (a i).S h * integralMode w a h I := by
    have u : Continuous (fun t => (a i).S h * products a I t) := continuous_const.mul continuous_products
    have v : Continuous (fun t => (a i).C h * products a J t) := continuous_const.mul continuous_products
    symm
    rw [← sub_eq_zero,integralMode,integralMode,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub (u.intervalIntegrable _ _)
        (v.intervalIntegrable _ _)]
    refine Eq.trans ?_ (raw c hc)
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [p,q,reverse]
    ring
  constructor
  · apply rule ∅ {i} (a j).C (Or.inl rfl)
    · intro t
      rw [mul _ (by simp)]
      simp [term]
    intro t
    rw [mul _ (by simp)]
    simp [term,ne.symm]
  apply rule {j} {i,j} (a j).S (Or.inr rfl)
  · intro t
    rw [mul _ (by simp)]
    simp [term,ne]
  intro t
  rw [mul _ (by simp)]
  simp [term]

assert_kernel_only raw_product

end Extended
end Reversal
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
