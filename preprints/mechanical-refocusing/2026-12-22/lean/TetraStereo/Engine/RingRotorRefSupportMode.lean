import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportNormalized

/-!
# Terminal products force the normalized sum above one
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

theorem product_bound {b : Fin n → ℝ} (hz : ∀ i, 0 < b i ∧ b i < 1)
    (I : Finset (Fin n)) : 1 - ∑ i ∈ I, b i ≤ ∏ i ∈ I, (1-b i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hz i).2.le))
    have nn : 0 ≤ ∑ j ∈ I, b j := Finset.sum_nonneg (fun j _ => (hz j).1.le)
    nlinarith [mul_nonneg (hz i).1.le nn]

theorem Tests.large (p : Tests a h) (hh : 0 < h) (i₀ : Fin n) : 1 < ∑ i, z a h i := by
  have k := product_bound (p.z_bounds hh) Finset.univ
  simp_rw [p.z_eq] at k
  rw [Finset.prod_pow,← p.total,
    show (∏ i, (a i).C h) = products a ∅ h by simp [products,term]] at k
  have nz : products a ∅ h ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => by simpa [term] using p.cos_ne i)
  have pos : 0 < ∑ i, z a h i := Finset.sum_pos'
    (fun i _ => (p.z_bounds hh i).1.le) ⟨i₀,Finset.mem_univ _,(p.z_bounds hh i₀).1⟩
  by_contra! l
  have m := lt_of_le_of_ne (sub_nonneg.mpr l) (by rw [← p.total]; exact nz.symm)
  rw [p.total] at k
  nlinarith

def NoCoefficients (n : ℕ) : Prop := ∀ (z : Fin n → ℝ) (u : Finset (Fin n) → ℝ),
    (∀ i, 0 < z i ∧ z i < 1) → (1 < ∑ i, z i) →
    (∀ I : Finset (Fin n), I.card ≤ 2 → u I = 0) →
    (∀ I : Finset (Fin n), I.Nonempty →
      (∑ i ∈ I, (1-z i) * u (I.erase i)) -
      (∑ i ∈ Iᶜ, z i * u (insert i I)) = 1 - (I.card : ℝ)) → False

theorem no_mode (no : NoCoefficients n) (i₀ : Fin n) (p : Tests a h) (hh : 0 < h) : False :=
  no (z a h) (residual a h) (p.z_bounds hh) (p.large hh i₀) (p.low i₀) p.normalized

assert_kernel_only product_bound
assert_kernel_only Tests.large
assert_kernel_only NoCoefficients
assert_kernel_only no_mode

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
