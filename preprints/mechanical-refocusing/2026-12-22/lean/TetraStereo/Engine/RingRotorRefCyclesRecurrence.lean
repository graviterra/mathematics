import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesPeriod

/-! # A return sequence using only positive integer increments -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Cycles

open Set Real Filter Endpoint Refocus
open scoped Topology InnerProductSpace

variable {f : ℝ → ℝ} {q v : ℝ → ℝ} {a b c t k : ℝ}

/-- The positive integer orbit comes arbitrarily close to its starting phase.
Consecutive differences of a subsequence suffice, even for rational periods. -/
theorem integer_return (hp : 0 < a) (s : ℝ) (h : Function.Periodic q a)
    (hq : Continuous q) :
    ∃ n : ℕ → ℕ, (∀ i, 0 < n i) ∧
      Tendsto (fun i => q (s + n i)) atTop (𝓝 (q s)) := by
  let r (j : ℕ) := Int.fract ((j:ℝ)/a)
  have hr (j : ℕ) : r j ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨y,_,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq hr
  let n (i : ℕ) := φ (i+1) - φ i
  have gt (i) : φ i < φ (i+1) := hφ (Nat.lt_succ_self _)
  refine ⟨n,fun i => Nat.sub_pos_of_lt (gt i),?_⟩
  have te : Tendsto (fun i => s + (r (φ (i+1)) - r (φ i))*a) atTop (𝓝 s) := by
    simpa only [Function.comp_def,sub_self,zero_mul,add_zero] using
      (tendsto_const_nhds (x := s)).add (((lim.comp (tendsto_add_atTop_nat 1)).sub lim).mul_const a)
  refine (hq.continuousAt.tendsto.comp te).congr (fun i => ?_)
  let z := ⌊(φ (i+1):ℝ)/a⌋ - ⌊(φ i:ℝ)/a⌋
  have eq : s + (r (φ (i+1)) - r (φ i))*a = s + n i - (z:ℝ)*a := by
    simp only [r,Int.fract,n,z,Int.cast_sub,Nat.cast_sub (gt i).le]
    field_simp; ring
  rw [Function.comp_apply,eq,h.sub_int_mul_eq]

assert_kernel_only integer_return
end TetraStereo.Engine.RingSaddle.Passage.Cycles
end
