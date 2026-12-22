import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityWitness
import TetraStereo.Engine.RingRotorRefStabilityDiagonal

/-! # Exact transfer of one-edge extremizers to measured discrepancies -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Transport

variable {R B m ε : ℝ} {Q : Type} [Fintype Q] {q : Q → Row P} {d : ℕ}
namespace Witness
variable {a b : System P J R} {i : ι} {u v : Atoms R}

theorem signal_gap (w : Witness a i u) (z : Witness b i v) (ht : 0 < h)
    (lo : ∀ k < n, gap u v k = 0) (r : Row P) :
    b.report r h n - a.report r h n = r.matrix J h n i * gap u v n := by
  have hl (k : ℕ) (hk : k < n) (j : ι) : |gap (a.atoms j) (b.atoms j) k| ≤ 0 := by
    by_cases hj : j = i
    · subst j
      rw [w.gap_self z,lo _ hk,abs_zero]
    · rw [w.gap_other z j hj,abs_zero]
  have d := sub_eq_zero.mp (norm_le_zero_iff.mp (a.diff_bound b le_rfl hl))
  rw [a.point b r ht,System.error,d,sub_self,add_zero,Finset.sum_eq_single i,w.gap_self z]
  · intro j _ hj
    rw [w.gap_other z j hj,mul_zero]
  · simp

theorem transfer (w : Witness a i u) (z : Witness b i v) (ht : 0 < h)
    (lo : ∀ k < n, gap u v k = 0) (r : Row P) (j : ℕ) (hj : j < n) :
    b.report r h j = a.report r h j := by
  apply sub_eq_zero.mp
  rw [w.signal_gap z ht (fun k hk => lo k (hk.trans hj)),lo _ hj,mul_zero]

end Witness

assert_kernel_only Witness.signal_gap
assert_kernel_only Witness.transfer
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
