import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Ring

/-! # One subsequence for all integer alphabets

Subtract two far-apart samples of a convergent sequence of rounding errors.
The absolute bit discrepancy tends to zero for every fixed radix.
-/
namespace Graviterra.Radix
open Filter Topology Real
noncomputable section

def rate (d : ℕ) := log (d : ℝ) / log 2

theorem rate_nonneg {d : ℕ} (hd : 0 < d) : 0 ≤ rate d :=
  div_nonneg (log_nonneg (by exact_mod_cast hd)) (log_nonneg (by norm_num))

theorem rate_two : rate 2 = 1 := by
  simp [rate, div_self (log_pos (show (1 : ℝ) < 2 by norm_num)).ne']

def amount (n d : ℕ) : ℕ := ⌊(n : ℝ) * rate d⌋₊
def rest (n d : ℕ) : ℝ := n * rate d - amount n d

theorem rest_bound (n d : ℕ) : rest n d ∈ Set.Icc (0 : ℝ) 1 := by
  rcases d.eq_zero_or_pos with e|e
  · simp [e, rest, amount, rate]
  exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (rate_nonneg e))),
    le_of_lt (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _))⟩

structure Clock where
  n : ℕ → ℕ
  grow : ∀ k, k < n k
  digits : ℕ → ℕ → ℕ
  binary : ∀ k, digits k 2 = n k
  exactRate : ∀ d, 0 < d → Tendsto (fun k => (digits k d : ℝ) - n k * rate d) atTop (𝓝 0)

theorem exists_clock : Nonempty Clock := by
  obtain ⟨x,_,u,hu,h⟩ := (isCompact_pi_infinite (fun _ : ℕ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1))).tendsto_subseq
      (x := rest) (fun n d => rest_bound n d)
  let j : ℕ → ℕ := fun k => k + k + 1
  have jt : Tendsto j atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => show k ≤ k+k+1 by omega) tendsto_id
  have step (k : ℕ) : u k + k < u (j k) := by
    have aux (l : ℕ) : u k + l ≤ u (k+l) := by
      induction l with
      | zero => simp
      | succ l ih => exact lt_of_le_of_lt ih (hu (Nat.lt_succ_self _))
    exact lt_of_le_of_lt (aux k) (hu (Nat.lt_succ_self _))
  refine ⟨⟨fun k => u (j k) - u k, fun k => by dsimp; have := step k; omega,
    fun k d => amount (u (j k)) d - amount (u k) d, ?_, ?_⟩⟩
  · intro k
    simp [amount,rate_two]
  intro d hd
  have r := tendsto_pi_nhds.mp h d
  have t := r.sub (r.comp jt)
  rw [sub_self] at t
  apply t.congr'
  refine Eventually.of_forall fun k => ?_
  have le : u k ≤ u (j k) := by have := step k; omega
  have a : amount (u k) d ≤ amount (u (j k)) d :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (rate_nonneg hd))
  dsimp only [Function.comp_apply, rest]
  rw [Nat.cast_sub a,Nat.cast_sub le,sub_mul]
  ring

#print axioms exists_clock
end
end Graviterra.Radix
