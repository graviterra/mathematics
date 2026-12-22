import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessSpatial
import TetraStereo.Engine.RingRotorRefWeightDrift

/-! # The full spatial return including the center of mass -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network

open Multi Multi.Modal Matrix
open scoped InnerProductSpace

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] (B : Network Ω ι)
    {h : ℝ} {w : ι → ℝ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The physical mean velocity, before multiplication by square roots of masses. -/
def meanVelocity (v : Pos Ω Y) : Y :=
  (B.translation ⬝ᵥ B.translation)⁻¹ • ∑ a, B.translation a • v a

/-- The same free velocity expressed in mass-normalized coordinates. -/
def driftVector (v : Pos Ω Y) : Pos Ω Y :=
  WithLp.toLp 2 fun a => B.translation a • B.meanVelocity v

omit [DecidableEq Ω] [Fintype ι] [FiniteDimensional ℝ Y] in
theorem centered_drift [Nonempty Ω] (v : Pos Ω Y) :
    ∑ a, B.translation a • (v - B.driftVector v) a = 0 := by
  have hn : B.translation ⬝ᵥ B.translation ≠ 0 := mt dotProduct_self_eq_zero.mp B.translation_ne
  simp only [driftVector,PiLp.sub_apply,smul_sub,smul_smul,Finset.sum_sub_distrib]
  rw [← Finset.sum_smul]
  change _ - (B.translation ⬝ᵥ B.translation) • B.meanVelocity v = 0
  rw [meanVelocity,smul_smul,mul_inv_cancel₀ hn,one_smul,sub_self]

omit [DecidableEq Ω] in
theorem free_drift (w : ι → ℝ) (v : Pos Ω Y) : linearBonds (B.edge Y) w (B.driftVector v) = 0 := by
  have e (i : ι) : B.edge Y i (B.driftVector v) = 0 := by
    rw [edge_apply]
    simp only [driftVector,WithLp.ofLp_toLp,smul_smul,translation,
      mul_inv_cancel₀ (B.pos _).ne',sub_self]
  simp [linearBonds_apply,assembled,e]

omit [DecidableEq Ω] in
/-- Equality for all launches at the complete return, with the sole displacement
equal to free uniform translation. -/
theorem spatial_drift [Nonempty Ω] (r : B.Refocus Y w h)
    {q v : ℝ → Pos Ω Y} (m : Motion (linearBonds (B.edge Y) w) q v) :
    q h = q 0 + h • B.driftVector (v 0) ∧ v h = v 0 := by
  let y := B.driftVector (v 0)
  have t : Motion (linearBonds (B.edge Y) w) (fun s => q s - s • y) (fun s => v s - y) := by
    constructor
    · intro s
      simpa using (m.position s).sub ((hasDerivAt_id' s).smul_const y)
    · intro s
      simpa [y,B.free_drift] using (m.velocity s).sub_const y
  obtain ⟨a,b⟩ := r.2 _ _ t (B.centered_drift _)
  exact ⟨sub_eq_iff_eq_add.mp (by simpa using a),sub_left_inj.mp b⟩

assert_kernel_only centered_drift
assert_kernel_only free_drift
assert_kernel_only spatial_drift
end TetraStereo.Engine.RingSaddle.Passage.Network
end
