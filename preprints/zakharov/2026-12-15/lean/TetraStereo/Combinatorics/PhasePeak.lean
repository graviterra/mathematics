import TetraStereo.KernelOnly
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite character test concentrated at the identity

For any positive distance δ, one choice of the two lengths works for
all unit vectors having at least one coordinate that far from 1.
-/

namespace Zakharov.Phase

open Finset
variable {ι : Type} [Fintype ι]

noncomputable def peak (m k : ℕ) (x : ι → ℂ) :=
  (∏ i, ∑ j : Fin m, (x i)^j.val)^k *
    ∏ i, ∑ j : Fin (k*m+1), ((x i)⁻¹)^j.val

private theorem sum_unit {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖∑ j : Fin m, z^j.val‖ ≤ (m:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hz]

private theorem sum_far {z : ℂ} {δ : ℝ} (hd : 0 < δ)
    (hz : ‖z‖ = 1) (hz' : δ ≤ ‖z - 1‖) (m : ℕ) :
    ‖∑ j : Fin m, z^j.val‖ ≤ 2 / δ := by
  rw [le_div_iff₀ hd, Fin.sum_univ_eq_sum_range (fun j => z^j)]
  refine (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans ?_
  rw [← norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow, hz, one_pow, norm_one]; norm_num)

private theorem small_factor {δ : ℝ} (hd : 0 < δ) {x : ι → ℂ}
    (hx : ∀ i, ‖x i‖ = 1) {i : ι} (hi : δ ≤ ‖x i - 1‖) (m : ℕ) :
    ‖∏ i, ∑ j : Fin m, (x i)^j.val‖ * m ≤
      2 / δ * (m:ℝ)^Fintype.card ι := by
  classical
  let f := fun a : ι => ‖∑ j : Fin m, (x a)^j.val‖
  let S := (univ : Finset ι).erase i
  have hf : 0 ≤ ∏ a ∈ S, f a := prod_nonneg fun _ _ => norm_nonneg _
  have hs : ∏ a ∈ S, f a ≤ ∏ _a ∈ S, (m:ℝ) :=
    prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => sum_unit (hx a) m
  have hr : (m:ℝ)^Fintype.card ι = (∏ _a ∈ S, (m:ℝ)) * m := by
    rw [show (m:ℝ)^Fintype.card ι = ∏ _a : ι, (m:ℝ) by simp]
    exact (prod_erase_mul _ (fun _ => (m:ℝ)) (mem_univ i)).symm
  rw [norm_prod, hr, ← mul_assoc]
  change (∏ a, f a) * m ≤ _
  rw [← mul_prod_erase _ f (mem_univ i)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (sum_far hd (hx i) hi m) hs hf (by positivity)) (by positivity)

private theorem wide_factor {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1)
    {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ‖∏ i, ∑ j : Fin (k*m+1), ((x i)⁻¹)^j.val‖ ≤
      (((k:ℝ)+1)*m)^Fintype.card ι := by
  have h : ((k*m+1:ℕ):ℝ) ≤ ((k:ℝ)+1)*m := by
    push_cast
    rw [add_mul,one_mul]
    exact add_le_add_right (by exact_mod_cast hm : (1:ℝ) ≤ m) _
  rw [norm_prod]
  refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _)
    (g := fun _ => ((k:ℝ)+1)*m) fun i _ => ?_) (by simp)
  exact (sum_unit (z := (x i)⁻¹) (by rw [norm_inv, hx, inv_one]) _).trans h

private theorem squeeze (d k : ℕ) (hk : k = d + 1)
    {m A B C : ℝ} (hm : 0 < m) (hC : 0 < C) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (size : C^k * ((k:ℝ)+1)^d < m)
    (hu : A*m ≤ C*m^d) (hv : B ≤ (((k:ℝ)+1)*m)^d) :
    A^k * B < (m^d)^k := by
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hm.le k)
  calc
    A^k * B * m^k = (A*m)^k * B := by rw [mul_pow]; ring
    _ ≤ (C*m^d)^k * (((k:ℝ)+1)*m)^d :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hA hm.le) hu k) hv hB (by positivity)
    _ = C^k * ((k:ℝ)+1)^d * (m^d)^k * m^d := by rw [mul_pow, mul_pow]; ring
    _ < m * (m^d)^k * m^d :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right size (by positivity)) (by positivity)
    _ = (m^d)^k * m^k := by rw [hk, pow_succ m]; ring

theorem away [Nonempty ι] {δ : ℝ} (hd : 0 < δ) :
    ∃ m k : ℕ, 0 < m ∧ ∀ x : ι → ℂ, (∀ i, ‖x i‖ = 1) →
      (∃ i, δ ≤ ‖x i - 1‖) → ‖peak m k x‖ < ((m:ℝ)^Fintype.card ι)^k := by
  let d := Fintype.card ι
  let k := d + 1
  obtain ⟨m, size⟩ := exists_nat_gt ((2/δ)^k * ((k:ℝ)+1)^d)
  have hm : 0 < (m:ℝ) := lt_trans (by positivity) size
  have hpos : 0 < m := Nat.cast_pos.mp hm
  refine ⟨m, k, hpos, ?_⟩
  rintro x hx ⟨i, hi⟩
  rw [peak, norm_mul, norm_pow]
  exact squeeze d k rfl hm (by positivity) (norm_nonneg _) (norm_nonneg _)
    size (small_factor hd hx hi m) (wide_factor hx hpos k)

assert_kernel_only away
end Zakharov.Phase
