import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportNegative

/-!
# A common scale for the integral recurrence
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

variable {n : ℕ} {w : Fin n → ℝ} {a : ∀ i, Clock.Wave (w i)}
    {I : Finset (Fin n)} {h t : ℝ}

def z (a : ∀ i, Clock.Wave (w i)) (h : ℝ) (i : Fin n) := -w i * (a i).S h ^ 2

def ratio (a : ∀ i, Clock.Wave (w i)) (h : ℝ) (i : Fin n) := (a i).S h / (a i).C h

def scale (a : ∀ i, Clock.Wave (w i)) (h : ℝ) (I : Finset (Fin n)) :=
  ∏ i ∈ I, ratio a h i

def residual (a : ∀ i, Clock.Wave (w i)) (h : ℝ) (I : Finset (Fin n)) :=
  integralMode w a h I / (integralMode w a h ∅ * scale a h I) - 1

theorem Tests.z_eq (_p : Tests a h) (i : Fin n) : 1 - z a h i = (a i).C h^2 := by
  unfold z
  linear_combination -(a i).law h

theorem Tests.z_bounds (p : Tests a h) (hh : 0 < h) (i : Fin n) :
    0 < z a h i ∧ z a h i < 1 := by
  exact ⟨mul_pos (neg_pos.mpr (p.negative hh i)) (sq_pos_of_ne_zero (p.sin_ne i)),
    sub_pos.mp ((p.z_eq i).symm ▸ sq_pos_of_ne_zero (p.cos_ne i))⟩

theorem Tests.ratio_ne (p : Tests a h) (i : Fin n) : ratio a h i ≠ 0 :=
  div_ne_zero (p.sin_ne i) (p.cos_ne i)

theorem Tests.scale_ne (p : Tests a h) (I : Finset (Fin n)) : scale a h I ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => p.ratio_ne i)

theorem Tests.empty_ne (p : Tests a h) (i : Fin n) : integralMode w a h ∅ ≠ 0 := by
  rw [(p.common i).1]
  exact mul_ne_zero (p.cos_ne i) (p.sin_ne i)

theorem Tests.total (p : Tests a h) : products a ∅ h = 1 - ∑ i, z a h i := by
  have e := empty a h
  have m (i : Fin n) : w i * integralMode w a h {i} = -z a h i := by
    rw [(p.common i).2,z,neg_mul,neg_neg]
  simp_rw [m] at e
  rw [Finset.sum_neg_distrib] at e
  linarith

theorem Tests.endpoint (p : Tests a h) (I : Finset (Fin n)) :
    products a I h = scale a h I * products a ∅ h := by
  induction I using Finset.induction_on with
  | empty => simp [scale]
  | @insert i I hi ih =>
    have e := erase_product a I i h
    rw [Finset.erase_eq_of_notMem hi] at e
    rw [insert_product,show scale a h (insert i I) = ratio a h i * scale a h I from
      Finset.prod_insert hi,mul_assoc,← ih,e,ratio]
    have c := p.cos_ne i
    field_simp

theorem Tests.low (p : Tests a h) (i₀ : Fin n) (I : Finset (Fin n)) (hc : I.card ≤ 2) :
    residual a h I = 0 := by
  rw [residual,sub_eq_zero,div_eq_iff (mul_ne_zero (p.empty_ne i₀) (p.scale_ne I)),one_mul]
  induction I using Finset.induction_on with
  | empty => simp [scale]
  | @insert i I hi ih =>
    have r : I.card ≤ 1 := by rw [Finset.card_insert_of_notMem hi] at hc; omega
    have eq : (a i).C h * integralMode w a h (insert i I) = (a i).S h * integralMode w a h I := by
      rcases Nat.eq_zero_or_pos I.card with e | e
      · rw [Finset.card_eq_zero.mp e]
        exact p.first i
      obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (by omega : I.card = 1)
      exact p.second i j (by simpa using hi)
    rw [ih (by omega)] at eq
    rw [show scale a h (insert i I) = ratio a h i * scale a h I from Finset.prod_insert hi,
      ratio]
    have c := p.cos_ne i
    field_simp
    linear_combination eq

assert_kernel_only z
assert_kernel_only ratio
assert_kernel_only scale
assert_kernel_only residual
assert_kernel_only Tests.z_eq
assert_kernel_only Tests.z_bounds
assert_kernel_only Tests.ratio_ne
assert_kernel_only Tests.scale_ne
assert_kernel_only Tests.empty_ne
assert_kernel_only Tests.total
assert_kernel_only Tests.endpoint
assert_kernel_only Tests.low

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
