import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportWave

/-!
# Integral recurrence for a list of modal occurrences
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

def term (a : ∀ i, Clock.Wave (w i)) (I : Finset (Fin n)) (i : Fin n) (t : ℝ) :=
  if i ∈ I then (a i).S t else (a i).C t

def products (a : ∀ i, Clock.Wave (w i)) (I : Finset (Fin n)) (t : ℝ) :=
  ∏ i, term a I i t

def integralMode (w : Fin n → ℝ) (a : ∀ i, Clock.Wave (w i)) (h : ℝ) (I : Finset (Fin n)) :=
  ∫ t in (0:ℝ)..h, products a I t

theorem continuous_term (i : Fin n) : Continuous (term a I i) := by
  unfold term
  split_ifs
  · exact (a i).cs
  exact (a i).cc

theorem continuous_products : Continuous (products a I) := continuous_finset_prod _
  (fun i _ => continuous_term i)

theorem insert_product (a : ∀ i, Clock.Wave (w i)) (I : Finset (Fin n)) (i : Fin n) (t : ℝ) :
    products a (insert i I) t =
      (∏ j ∈ Finset.univ.erase i, term a I j t) * (a i).S t := by
  rw [products,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp [term,(Finset.mem_erase.mp hj).1]
  simp [term]

theorem erase_product (a : ∀ i, Clock.Wave (w i)) (I : Finset (Fin n)) (i : Fin n) (t : ℝ) :
    products a (I.erase i) t =
      (∏ j ∈ Finset.univ.erase i, term a I j t) * (a i).C t := by
  rw [products,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp [term,(Finset.mem_erase.mp hj).1]
  simp [term]

theorem products_deriv (a : ∀ i, Clock.Wave (w i)) (I : Finset (Fin n)) (t : ℝ) :
    HasDerivAt (products a I) ((∑ i ∈ I, products a (I.erase i) t) +
      ∑ i ∈ Iᶜ, w i * products a (insert i I) t) t := by
  let d := fun i => if i ∈ I then (a i).C t else w i * (a i).S t
  have e (i : Fin n) : HasDerivAt (term a I i) (d i) t := by
    unfold term d
    split_ifs
    · exact (a i).dS t
    exact (a i).dC t
  have p := HasDerivAt.fun_finset_prod (u := Finset.univ) (fun i _ => e i)
  rw [← Finset.sum_add_sum_compl I] at p
  convert p using 1
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by simp [erase_product,d,hi]
  exact Finset.sum_congr rfl fun i hi => by
    simp [insert_product,d,Finset.mem_compl.mp hi]
    ring

theorem recurrence (a : ∀ i, Clock.Wave (w i)) (h : ℝ) (I : Finset (Fin n)) :
    (∑ i ∈ I, integralMode w a h (I.erase i)) +
      (∑ i ∈ Iᶜ, w i * integralMode w a h (insert i I)) =
        products a I h - products a I 0 := by
  let f := fun i t => products a (I.erase i) t
  let g := fun i t => w i * products a (insert i I) t
  have cf (i) : Continuous (f i) := continuous_products
  have cg (i) : Continuous (g i) := continuous_const.mul continuous_products
  have u : Continuous (fun t => ∑ i ∈ I, f i t) := continuous_finset_sum _ (fun i _ => cf i)
  have v : Continuous (fun t => ∑ i ∈ Iᶜ, g i t) := continuous_finset_sum _ (fun i _ => cg i)
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => products_deriv a I t) ((u.add v).intervalIntegrable 0 h)
  rw [intervalIntegral.integral_add (u.intervalIntegrable _ _) (v.intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum (fun i _ => (cf i).intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum (fun i _ => (cg i).intervalIntegrable _ _)] at k
  simpa only [integralMode,f,g,intervalIntegral.integral_const_mul] using k

assert_kernel_only term
assert_kernel_only products
assert_kernel_only integralMode
assert_kernel_only continuous_term
assert_kernel_only continuous_products
assert_kernel_only insert_product
assert_kernel_only erase_product
assert_kernel_only products_deriv
assert_kernel_only recurrence

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
