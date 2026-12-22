import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightSpectrum

/-! # A dense family of simple rational frequencies with one translation -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Matrix
open scoped Topology

variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {n k : ℕ} {u : ι → σ → ℝ} {w : ι → ℝ} {a : Fin n → ι}

/-- Distinct residue classes keep the rounded frequencies simple,
including when the starting eigenvalues coincide. -/
def lattice (z : σ) (v : σ → ℝ) (s : ℝ) (i : σ) : ℕ :=
  if i = z then 0 else ((Fintype.equivFin σ i).val+1) +
    (Fintype.card σ+1) * ⌊Real.sqrt (v i) * s⌋₊

theorem lattice_injective (z : σ) (v : σ → ℝ) (s : ℝ) :
    Function.Injective (lattice z v s) := by
  intro i j hij
  by_cases hi : i = z
  · by_cases hj : j = z
    · exact hi.trans hj.symm
    simp only [lattice,if_pos hi,if_neg hj] at hij
    omega
  by_cases hj : j = z
  · simp only [lattice,if_neg hi,if_pos hj] at hij
    omega
  have h := congrArg (· % (Fintype.card σ+1)) hij
  simp only [lattice,if_neg hi,if_neg hj,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.succ_lt_succ ((Fintype.equivFin σ i).isLt)),
    Nat.mod_eq_of_lt (Nat.succ_lt_succ ((Fintype.equivFin σ j).isLt))] at h
  exact (Fintype.equivFin σ).injective (Fin.ext (Nat.succ.inj h))

def squares (d : ℝ) (m : σ → ℕ) (i : σ) : ℝ := ((m i:ℝ) / d)^2

omit [DecidableEq σ] [Fintype σ] in
theorem squares_injective {d : ℝ} {m : σ → ℕ} (hd : 0 < d) (hm : Function.Injective m) :
    Function.Injective (squares d m) := by
  intro i j h
  have e := (sq_eq_sq₀ (show 0 ≤ (m i:ℝ) / d by positivity)
    (show 0 ≤ (m j:ℝ) / d by positivity)).mp h
  exact hm (Nat.cast_injective (R:=ℝ) ((div_left_inj' hd.ne').mp e))

theorem lattice_limit {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) {z : σ} (hz : v z = 0) :
    Tendsto (fun N : ℕ => squares (((Fintype.card σ+1)*N:ℕ):ℝ) (lattice z v N))
      atTop (𝓝 v) := by
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases h : i = z
  · subst i
    simp [squares,lattice,hz]
  have e : Tendsto (fun s : ℝ => ((Fintype.equivFin σ i).val+1:ℝ) /
      ((Fintype.card σ:ℝ)+1) * s⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul
      (((Fintype.equivFin σ i).val+1:ℝ) / ((Fintype.card σ:ℝ)+1))
  have g := ((tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg (v i))).add e).pow 2
  rw [add_zero,Real.sq_sqrt (hv i)] at g
  apply (g.comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  simp only [Function.comp_apply,squares,lattice,if_neg h,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  field_simp
  ring

assert_kernel_only lattice_injective
assert_kernel_only squares_injective
assert_kernel_only lattice_limit
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
