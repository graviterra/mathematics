import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportCommon

/-!
# Every participating frequency is strictly oscillatory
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

theorem Tests.nonneg (p : Tests a h) (hh : 0 < h) (i : Fin n) (hi : 0 ≤ w i)
    (j : Fin n) : 0 ≤ w j := by
  by_contra! bad
  obtain ⟨c,s⟩ := growing (a i) hi hh.le
  have b := bounded (a j) bad hh (p.sin_ne j)
  rw [← (p.common j).1,(p.common i).1] at b
  exact (not_lt_of_ge (le_trans (le_trans s
    (le_mul_of_one_le_left (hh.le.trans s) c)) (le_abs_self _))) b

theorem Tests.negative (p : Tests a h) (hh : 0 < h) (i : Fin n) : w i < 0 := by
  by_contra! bad
  have f (j : Fin n) := p.nonneg hh i bad j
  let g := fun t => (a i).S h * products a ∅ t - (a i).C h * products a {i} t
  have cg : Continuous g := (continuous_const.mul continuous_products).sub
    (continuous_const.mul continuous_products)
  have pos (t : ℝ) (ht : t ∈ Icc 0 h) :
      h-t ≤ g t := by
    have e := erase_product a ∅ i t
    rw [Finset.erase_empty] at e
    have z : g t = (∏ j ∈ Finset.univ.erase i, term a ∅ j t) * (a i).S (h-t) := by
      unfold g
      rw [show ({i} : Finset (Fin n)) = insert i ∅ by rfl,insert_product,e,
        reverse (a i) h t]
      ring
    rw [z]
    have k := (growing (a i) bad (sub_nonneg.mpr ht.2)).2
    refine k.trans (le_mul_of_one_le_left ((sub_nonneg.mpr ht.2).trans k) ?_)
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod
      (s := Finset.univ.erase i) (f := fun _ => (1:ℝ)) (g := fun j => term a ∅ j t)
      (fun _ _ => zero_le_one) (fun j _ => by simpa [term] using (growing (a j) (f j) ht.1).1)
  have hp := intervalIntegral.integral_pos hh cg.continuousOn
    (fun t ht => (sub_nonneg.mpr ht.2).trans (pos t ⟨ht.1.le,ht.2⟩)) ⟨0,left_mem_Icc.mpr hh.le,
      (sub_pos.mpr hh).trans_le (pos 0 (left_mem_Icc.mpr hh.le))⟩
  have e := p.first i
  unfold integralMode at e
  have c₁ : Continuous (fun t => (a i).S h * products a ∅ t) :=
    continuous_const.mul continuous_products
  have c₂ : Continuous (fun t => (a i).C h * products a {i} t) :=
    continuous_const.mul continuous_products
  unfold g at hp
  rw [intervalIntegral.integral_sub (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,e,sub_self] at hp
  exact lt_irrefl _ hp

assert_kernel_only Tests.nonneg
assert_kernel_only Tests.negative

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
