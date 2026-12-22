import TetraStereo.Gaussian.MatrixSlotsGrid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find

/-!
# Graviterra — a slow finite schedule with a vanishing discarded fraction

The level may grow arbitrarily slowly. We require just that every
fixed level is eventually reached and that the omitted rows occupy
a proportion tending to zero. Distinct infinite words are eventually
separated on all the selected levels.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Filter
open scoped Topology

def scale (b : ℕ) :=
  Nat.findGreatest (fun r => width r * (r+1) ≤ b) b

theorem growing : Tendsto scale atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop (width r * (r+1))] with b hb hw
  exact Nat.le_findGreatest hb hw

theorem separates {a c : Branch} (h : a ≠ c) :
    ∀ᶠ b in atTop, start (scale b) a ≠ start (scale b) c := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  filter_upwards [growing.eventually (eventually_ge_atTop (i+1))] with b hb
  exact fun e => hi (congrFun e ⟨i,hb⟩)

theorem spill_bound (b : ℕ) (h : width 0 ≤ b) :
    ((spill b (scale b)).card : ℝ) / 2^b ≤ 1 / ((scale b : ℝ)+1) := by
  have e : width (scale b) * (scale b + 1) ≤ b := by
    apply Nat.findGreatest_spec (P := fun r => width r * (r+1) ≤ b) (Nat.zero_le b)
    simpa using h
  have w : (spill b (scale b)).card ≤ width (scale b) := by
    rw [spill_card]
    exact (Nat.mod_lt _ (width_pos _)).le
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ w).trans (e.trans Nat.lt_two_pow_self.le)

theorem spill_negligible :
    Tendsto (fun b => ((spill b (scale b)).card : ℝ) / 2^b) atTop (𝓝 0) := by
  have t : Tendsto (fun b => ((scale b : ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp growing)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := (1:ℝ))).div_atTop t)
    (Eventually.of_forall fun _ => by positivity)
    ((eventually_ge_atTop (width 0)).mono spill_bound)

#print axioms growing
#print axioms separates
#print axioms spill_bound
#print axioms spill_negligible

end Graviterra.MatrixSlots
