import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A first-crossing argument for the integrated fixed-width rank
    inequality. The parameter T truncates the exponential moment. -/
namespace Graviterra.TailBarrier
noncomputable section

def rate : ℝ := 1/33554432

theorem small : Real.exp (192*rate) ≤ 1+1/160000 := by
  unfold rate
  exact le_trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    (by norm_num)

def integrated (p error g : ℝ) : Prop :=
  (1/16 - 4*p)*(g - (Real.exp (192*rate) - 1)) ≤
    8*(Real.exp (192*rate)-1)*(1+g) +
    4*Real.exp (128*rate)*(p+g)^2 + error/1024

theorem forbidden {p error : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/4096)
    (he : error ≤ 1/16) : ¬ integrated p error (1/256) := by
  have hs := small
  have ht : Real.exp (128*rate) ≤ 1+1/160000 :=
    le_trans (Real.exp_le_exp.mpr (by unfold rate; norm_num)) hs
  have h1 : (1/16 - 4*(1/4096:ℝ))*(1/256 - 1/160000) ≤
      (1/16 - 4*p)*(1/256 - (Real.exp (192*rate) - 1)) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have h2 : Real.exp (128*rate)*(p+1/256)^2 ≤ (1+1/160000:ℝ)*(1/4096+1/256)^2 := by
    apply mul_le_mul ht _ (sq_nonneg _) (by norm_num)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  unfold integrated
  linarith

theorem barrier {p D T : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/4096)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (he : D * Real.exp (T*rate) ≤ 1/16)
    (g : ℝ → ℝ) (cg : ContinuousOn g (Set.Icc 0 T)) (hz : g 0 = 0)
    (h : ∀ t ∈ Set.Icc 0 T, integrated p (D * Real.exp (t*rate)) (g t)) :
    g T < 1/256 := by
  by_contra! high
  have hit : (1/256:ℝ) ∈ Set.Icc (g 0) (g T) := ⟨by rw [hz]; norm_num,high⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hT cg hit
  have h' := h t ht
  rw [eq] at h'
  exact forbidden hp hq (le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (by unfold rate; norm_num))) hD) he) h'

variable {ι : Type*} [Fintype ι]

def moment (w x : ι → ℝ) (t : ℝ) :=
  ∑ i, w i * (Real.exp (min |x i| t * rate) - 1)

theorem finite {p D T : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/4096)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (he : D * Real.exp (T*rate) ≤ 1/16)
    (w x : ι → ℝ)
    (h : ∀ t ∈ Set.Icc 0 T, integrated p (D * Real.exp (t*rate)) (moment w x t)) :
    moment w x T < 1/256 := by
  apply barrier hp hq hD hT he _ _ _ h
  · apply Continuous.continuousOn
    unfold moment
    fun_prop
  · simp [moment]

#print axioms forbidden
#print axioms finite
end
end Graviterra.TailBarrier
