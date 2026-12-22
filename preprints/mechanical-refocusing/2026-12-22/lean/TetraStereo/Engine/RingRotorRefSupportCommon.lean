import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportProducts

/-!
# The two common modal moments without division by a terminal cosine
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

structure Tests (a : ∀ i, Clock.Wave (w i)) (h : ℝ) : Prop where
  many : ∀ i, ∃ j, j ≠ i ∧ (a j).S h ≠ 0
  first : ∀ i, (a i).C h * integralMode w a h {i} = (a i).S h * integralMode w a h ∅
  second : ∀ i j, i ≠ j →
    (a i).C h * integralMode w a h {i,j} = (a i).S h * integralMode w a h {j}

theorem initial_zero (a : ∀ i, Clock.Wave (w i)) (hi : I.Nonempty) : products a I 0 = 0 := by
  obtain ⟨i,hi⟩ := hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [term,hi,(a i).S0])

theorem empty (a : ∀ i, Clock.Wave (w i)) (h : ℝ) :
    (∑ i, w i * integralMode w a h {i}) = products a ∅ h - 1 := by
  have e : products a ∅ 0 = 1 := Finset.prod_eq_one (fun i _ => by simp [term,(a i).C0])
  simpa [e] using recurrence a h ∅

theorem Tests.linear (p : Tests a h) (i : Fin n) :
    (a i).C h * integralMode w a h ∅ =
      (a i).S h * (1 + w i * integralMode w a h {i}) := by
  have rel : (a i).C h * products a {i} h = (a i).S h * products a ∅ h := by
    rw [show ({i} : Finset (Fin n)) = insert i ∅ by rfl,insert_product]
    have e := erase_product a ∅ i h
    rw [Finset.erase_empty] at e
    rw [e]; ring
  have k := recurrence a h {i}
  rw [initial_zero a (Finset.singleton_nonempty i),sub_zero,Finset.sum_singleton,
      Finset.erase_singleton] at k
  rw [← k,mul_add,Finset.mul_sum] at rel
  have b : (∑ j ∈ ({i} : Finset (Fin n))ᶜ, (a i).C h *
      (w j * integralMode w a h (insert j {i}))) =
      (a i).S h * ∑ j ∈ ({i} : Finset (Fin n))ᶜ, w j * integralMode w a h {j} := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have ne : i ≠ j := Ne.symm (by simpa using hj)
    rw [Finset.pair_comm,mul_left_comm,p.second i j ne]
    ring
  rw [b] at rel
  have e := empty a h
  rw [← Finset.sum_add_sum_compl {i},Finset.sum_singleton] at e
  linear_combination rel - (a i).S h * e

theorem Tests.common (p : Tests a h) (i : Fin n) :
    integralMode w a h ∅ = (a i).C h * (a i).S h ∧
    integralMode w a h {i} = (a i).S h ^ 2 := by
  have f := p.first i
  have g := p.linear i
  have r := (a i).law h
  constructor
  · linear_combination (a i).C h * g + (a i).S h * w i * f - integralMode w a h ∅ * r
  linear_combination (a i).C h * f + (a i).S h * g - integralMode w a h {i} * r

theorem Tests.cos_ne (p : Tests a h) (i : Fin n) : (a i).C h ≠ 0 := by
  intro z
  obtain ⟨j,ne,ns⟩ := p.many i
  have e := p.second i j ne.symm
  rw [z,zero_mul,(p.common j).2] at e
  have zz := (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero 2 ns)
  have law := (a i).law h
  simp [z,zz] at law

theorem Tests.sin_ne (p : Tests a h) (i : Fin n) : (a i).S h ≠ 0 := by
  intro z
  obtain ⟨j,_,ns⟩ := p.many i
  have e := (p.common i).1.symm.trans (p.common j).1
  rw [z,mul_zero] at e
  exact mul_ne_zero (p.cos_ne j) ns e.symm

assert_kernel_only Tests
assert_kernel_only initial_zero
assert_kernel_only empty
assert_kernel_only Tests.linear
assert_kernel_only Tests.common
assert_kernel_only Tests.cos_ne
assert_kernel_only Tests.sin_ne

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
