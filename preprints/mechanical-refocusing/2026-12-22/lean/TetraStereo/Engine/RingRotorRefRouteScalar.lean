import TetraStereo.KernelOnly
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Darboux rigidity of quarter times -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory
open scoped Topology

variable {V T A : ℝ → ℝ} {h r a b : ℝ}

def action (V : ℝ → ℝ) (r E : ℝ) := ∫ x in (0:ℝ)..r, √(2*(E-V x))

theorem discrete (hh : 0 < h) (S : Set ℝ) (hs : OrdConnected S)
    (grid : ∀ t ∈ S, ∃ n : ℕ, 0 < n ∧ t = h/(2*n)) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  have le {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) : u ≤ v := by
    by_contra! bad
    obtain ⟨n,hn,rfl⟩ := grid u hu
    obtain ⟨m,hm,rfl⟩ := grid v hv
    have l : (2:ℝ)*n < 2*m := (div_lt_div_iff_of_pos_left hh (by positivity) (by positivity)).mp bad
    have k : n < m := by exact_mod_cast (show (n:ℝ) < m by linarith)
    have p : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
    have mem : h/(2*n+1) ∈ S := hs.out hv hu
      ⟨div_le_div_of_nonneg_left hh.le (by positivity) (by linarith),
       div_le_div_of_nonneg_left hh.le (by positivity) (by linarith)⟩
    obtain ⟨j,hj,e⟩ := grid _ mem
    have eq := (div_eq_div_iff (by positivity) (by positivity)).mp e
    have f : (2:ℝ)*j = 2*n+1 := mul_left_cancel₀ hh.ne' eq
    have : 2*j = 2*n+1 := by exact_mod_cast f
    omega
  exact le_antisymm (le ha hb) (le hb ha)

theorem constant_time (hh : 0 < h) (der : ∀ E > 0, HasDerivAt A (T E) E)
    (grid : ∀ E > 0, ∃ n : ℕ, 0 < n ∧ T E = h/(2*n)) :
    0 < T 1 ∧ ∀ E > 0, T E = T 1 := by
  have c : OrdConnected (T '' Ioi 0) := ordConnected_Ioi.image_hasDerivWithinAt
    (f := A) (fun x hx => (der x hx).hasDerivWithinAt)
  constructor
  · obtain ⟨n,hn,e⟩ := grid 1 one_pos
    rw [e]; positivity
  intro E hE
  refine discrete hh _ c ?_ ⟨E,hE,rfl⟩ ⟨1,mem_Ioi.mpr one_pos,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact grid _ hx

theorem linear_action (cv : Continuous V) (nonneg : ∀ x ≥ 0, 0 ≤ V x)
    (hr : 0 < r) (hb : 0 ≤ b) (lo : b ≤ V r)
    (der : ∀ E ∈ Ioo 0 (V r), HasDerivAt (action V r) a E) :
    action V r b = a*b := by
  have ct : Continuous (action V r) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun E x => √(2*(E-V x)))
    unfold Function.uncurry
    fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb ct.continuousOn
    (fun x hx => der x ⟨hx.1,hx.2.trans_le lo⟩) (intervalIntegrable_const (a := 0) (b := b))
  have z : action V r 0 = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ : ℝ => (0:ℝ)) ?_).trans (by simp)
    intro x hx
    rw [uIcc_of_le hr.le] at hx
    exact sqrt_eq_zero_of_nonpos (by linarith [nonneg x hx.1])
  rw [intervalIntegral.integral_const,z,sub_zero,sub_zero,smul_eq_mul,mul_comm] at eq
  exact eq.symm

assert_kernel_only action
assert_kernel_only discrete
assert_kernel_only constant_time
assert_kernel_only linear_action

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
