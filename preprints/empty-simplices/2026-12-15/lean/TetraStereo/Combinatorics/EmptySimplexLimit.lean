import TetraStereo.Combinatorics.EmptySimplexOrdinary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A leading coefficient without a uniform optimizing prime -/

open Filter Topology
namespace EmptySimplex

def costs : Set ℝ := {x | ∃ b r : ℕ, 1 < b ∧ Block b r ∧ x = (r : ℝ) / Real.log b}
noncomputable def coefficient : ℝ := sInf costs


theorem costs_nonempty : costs.Nonempty :=
  ⟨_,2,1,by decide,binary_block (by decide),rfl⟩

theorem lower_cost : 1 / Real.log 4 ∈ lowerBounds costs := by
  rintro _ ⟨b,r,hb,h,rfl⟩
  have hbl : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hfl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have lb : Real.log b ≤ Real.log ((4:ℝ)^r) :=
    Real.log_le_log (by positivity) (by exact_mod_cast block_cap h)
  rw [Real.log_pow] at lb
  exact (div_le_div_iff₀ hfl hbl).mpr (by simpa using lb)

theorem coefficient_pos : 0 < coefficient := by
  exact lt_of_lt_of_le (div_pos one_pos (Real.log_pos (by norm_num : (1:ℝ)<4)))
    (le_csInf costs_nonempty lower_cost)

theorem cost_below {d : ℕ} (hd : 0 < d) :
    coefficient ≤ (deficit d : ℝ) / Real.log (↑(d+1 : ℕ) : ℝ) := by
  exact csInf_le ⟨_,lower_cost⟩ ⟨d+1,deficit d,by omega,deficit_spec d,rfl⟩

theorem one_block_error {d b r : ℕ} (hd : 0 < d) (hb : 1 < b) (h : Block b r) :
    (deficit d : ℝ) / Real.log (↑(d+1 : ℕ) : ℝ) ≤
    r / Real.log b + r / Real.log (↑(d+1 : ℕ) : ℝ) := by
  have hn : 1 < d+1 := by omega
  have hlog : 0 < Real.log (↑(d+1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hb' : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  let m := Nat.clog b (d+1)
  have hmp : 0 < m := Nat.clog_pos hb hn
  have hmp' : (m.pred:ℝ) + 1 = (m:ℝ) := by exact_mod_cast Nat.succ_pred_eq_of_pos hmp
  have upper : Real.log ((b:ℝ)^m.pred) ≤ Real.log (↑(d+1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Nat.pow_pred_clog_lt_self hb hn).le)
  rw [Real.log_pow] at upper
  have hu : (deficit d:ℝ) ≤ (m:ℝ)*r := by exact_mod_cast block_bound h hb d
  refine (div_le_div_of_nonneg_right hu hlog.le).trans ?_
  rw [← hmp',add_mul,one_mul,add_div]
  refine add_le_add_left ?_ _
  apply (div_le_div_iff₀ hlog hb').mpr
  convert mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg (α := ℝ) r) using 1 <;> ring

theorem leading :
    Tendsto (fun d : ℕ ↦ (↑(d - maximumRank d) : ℝ) / Real.log (↑(d+1 : ℕ) : ℝ))
      atTop (𝓝 coefficient) := by
  have eq (d : ℕ) : d - maximumRank d = deficit d := Nat.sub_sub_self (deficit_le d)
  simp_rw [eq]
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact hx.trans_le (cost_below hd)
  · intro x hx
    obtain ⟨_,⟨b,r,hb,h,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt costs_nonempty hx
    have hl : Tendsto (fun d : ℕ ↦ Real.log (↑(d+1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have err := (hl.const_div_atTop r).eventually_lt_const (sub_pos.mpr hlt)
    filter_upwards [eventually_gt_atTop 0,err] with d hd he
    exact (one_block_error hd hb h).trans_lt (by linarith)

assert_kernel_only coefficient_pos
assert_kernel_only leading

end EmptySimplex
