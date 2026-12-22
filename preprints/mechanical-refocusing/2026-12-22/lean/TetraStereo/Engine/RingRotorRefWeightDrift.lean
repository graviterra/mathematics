import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightReturn

/-! # Translational drift at a complete internal return -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Matrix
open scoped Topology

variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {n k : ℕ} {u : ι → σ → ℝ} {w : ι → ℝ} {a : Fin n → ι}

variable {h : ℝ} {x : σ → ℝ}

/-- Orthogonal projection onto the free translation direction. -/
def translationPart (x : σ → ℝ) (v : EuclideanSpace ℝ σ) :=
  ((x ⬝ᵥ ⇑v) / (x ⬝ᵥ x)) • (WithLp.toLp 2 x : EuclideanSpace ℝ σ)

omit [DecidableEq σ] in
theorem translationPart_center (hx : x ≠ 0) (v : EuclideanSpace ℝ σ) :
    x ⬝ᵥ ⇑(v - translationPart x v) = 0 := by
  have hn : x ⬝ᵥ x ≠ 0 := mt dotProduct_self_eq_zero.mp hx
  simp [translationPart,dotProduct_sub,dotProduct_smul,div_mul_cancel₀ _ hn]

/-- The full return on arbitrary launches includes precisely the translational drift. -/
theorem LinearReturn.drift (r : LinearReturn u w x h) (hx : x ≠ 0)
    (ht : ∀ e, u e ⬝ᵥ x = 0) {q v : ℝ → EuclideanSpace ℝ σ}
    (m : Motion (springOp u w) q v) :
    q h = q 0 + h • translationPart x (v 0) ∧ v h = v 0 := by
  let y := translationPart x (v 0)
  have hz : springOp u w y = 0 := by
    have z : springOp u w (WithLp.toLp 2 x) = 0 := by
      change -((stiffness u w).toEuclideanLin (WithLp.toLp 2 x)) = 0
      simp [stiffness_apply,ht]
    simp [y,translationPart,z]
  have t : Motion (springOp u w) (fun s => q s - s • y) (fun s => v s - y) := by
    constructor
    · intro s
      simpa using (m.position s).sub ((hasDerivAt_id' s).smul_const y)
    · intro s
      simpa [hz] using (m.velocity s).sub_const y
  obtain ⟨a,b⟩ := r.2 _ _ t (translationPart_center hx _)
  exact ⟨sub_eq_iff_eq_add.mp (by simpa using a),sub_left_inj.mp b⟩

assert_kernel_only translationPart_center
assert_kernel_only LinearReturn.drift
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
