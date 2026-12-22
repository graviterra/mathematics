import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessSimple
import TetraStereo.Engine.RingRotorRefWeightReturn
import TetraStereo.Engine.RingRotorRefGraphCoordinates

/-! # Prescribed linear return on any fixed graph -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Multi
variable {h : ℝ}

theorem return_time [Nonempty Ω] (s : B.Joined Finset.univ) (hh : 0 < h) :
    ∃ w, (∀ i, 0 < w i) ∧ PairRank (profiles (degree Ω) B.vec w) ∧
      Nonempty (Multi.Modal.Resonance B.vec w h) ∧ LinearReturn B.vec w B.translation h := by
  obtain ⟨a,ha⟩ := B.independent s
  exact prescribed (a := a) B.translation_ne B.translate ha (B.witness s) hh

open scoped InnerProductSpace
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
theorem coefficient (i : ι) (a : Ω) : B.vec i a = B.s a i * B.c a := by
  by_cases l : a = B.l i
  · subst a
    rw [B.vec_left,B.left,one_mul]
  by_cases r : a = B.r i
  · subst a
    rw [B.vec_right,B.right,neg_one_mul]
  simp [B.vec_away l r,s,l,r]

omit [DecidableEq ι] in
theorem spatial (y : Y) (x : Pos Ω Y) (w : ι → ℝ) :
    proj Y y (linearBonds (B.edge Y) w x) =
      springOp B.vec w (proj Y y x) := by
  rw [linearBonds_apply,assembled,map_sum]
  change _ = -((stiffness B.vec w).toLpLin 2 2 (proj Y y x))
  rw [toLpLin_apply,stiffness_apply]
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_neg,WithLp.ofLp_sum]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  funext a
  change ⟪y,(B.edge Y i).adjoint ((-w i) • B.edge Y i x) a⟫_ℝ = _
  rw [B.entry,real_inner_smul_right,real_inner_smul_right,B.edge_apply,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,B.dot_vec,
    Pi.neg_apply,Pi.smul_apply,smul_eq_mul,B.coefficient]
  change _ = -(w i * (B.c (B.l i)*⟪y,x (B.l i)⟫_ℝ -
    B.c (B.r i)*⟪y,x (B.r i)⟫_ℝ) * (B.s a i * B.c a))
  ring

assert_kernel_only return_time
assert_kernel_only coefficient
assert_kernel_only spatial
end TetraStereo.Engine.RingSaddle.Passage.Network
end
