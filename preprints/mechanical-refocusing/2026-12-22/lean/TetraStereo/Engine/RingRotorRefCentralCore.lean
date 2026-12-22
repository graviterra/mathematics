import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCentralCut

/-!
# Singular repulsion with a possibly dissociating exterior

Divergence of the potential at the excluded point protects a neighborhood of
each launch for all real times. A single bounded-force model covers that
neighborhood. Neither a compact energy shell nor a bound on launch speeds
is required.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Punctured

open Set Filter
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U Q : X → ℝ} {Ω : Set X} {F H : X → X} {x p : X} {a B : ℝ}

structure Core (F : X → X) (U : X → ℝ) : Prop where
  work : WorkOn puncture F U
  smooth : ∀ x ≠ 0, ContDiffAt ℝ 2 U x
  barrier : ∀ B : ℝ, ∃ a > (0:ℝ), ∀ x ≠ 0, ‖x‖ ≤ a → B ≤ U x
  tail : ∃ R K : ℝ, ∀ x, R < ‖x‖ → ‖F x‖ ≤ K

omit [InnerProductSpace ℝ X] in
theorem cut_low (ha : 0 < a) (hb : ∀ x ≠ 0, ‖x‖ ≤ a → B ≤ U x)
    (hx : cut U B a x < B) : a < ‖x‖ := by
  by_contra! hr
  by_cases hz : x = 0
  · rw [cut_zero ha (by rw [hz,norm_zero]; positivity)] at hx
    exact (lt_irrefl B) hx
  exact hx.not_ge (le_add_of_nonneg_right
    (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (hb x hz hr))))

/-- A bounded smooth model that agrees on both low sublevels. -/
structure Cutoff (Ω : Set X) (F : X → X) (U : X → ℝ) (B : ℝ)
    (H : X → X) (Q : X → ℝ) : Prop where
  work : Work H Q
  regular : ContDiff ℝ 1 H
  bound : ∃ K : ℝ, ∀ x, ‖H x‖ ≤ K
  agree : ∀ x, Q x < B → x ∈ Ω ∧ H x = F x ∧ Q x = U x
  cover : ∀ x ∈ Ω, U x < B → Q x = U x

theorem Cutoff.matches (c : Cutoff Ω F U B H Q)
    {z : X × X} (hz : kinetic z.2 + Q z.1 < B) : Matches Ω F H z := by
  intro q v hq hv
  have hi : kinetic (v 0) + Q (q 0) < B := by rw [hq,hv]; exact hz
  have tr := c.work.transport (G := F) (fun _ he => (c.agree _ he).2.1) hi
  refine ⟨fun m => ⟨tr.mpr m,fun t => ?_⟩,fun m => tr.mp m.1⟩
  have lo : Q (q t) < B :=
    (le_add_of_nonneg_left (show 0 ≤ kinetic (v t) by unfold kinetic; positivity)).trans_lt
      ((m.energy c.work 0 t).trans_lt hi)
  exact (c.agree _ lo).1

variable [FiniteDimensional ℝ X]

theorem Cutoff.patch (c : Cutoff Ω F U B H Q) (hx : x ∈ Ω)
    (hi : kinetic p + U x < B) : Patch Ω F (x,p) := by
  obtain ⟨K,hk⟩ := c.bound
  have hu : U x < B := (le_add_of_nonneg_left
    (show 0 ≤ kinetic p by unfold kinetic; positivity)).trans_lt hi
  have he : kinetic p + Q x < B := by rw [c.cover x hx hu]; exact hi
  have ct : Continuous (fun w : X × X => kinetic w.2 + Q w.1) :=
    ((continuous_snd.norm.pow 2).div_const 2).add (c.work.diff.continuous.comp continuous_fst)
  refine ⟨H,_,bounded_complete c.regular hk,c.regular,c.work,?_⟩
  filter_upwards [(ct.continuousAt (x := (x,p))).eventually (gt_mem_nhds he)] with w hw
  exact c.matches hw

theorem Core.cutoff (hu : Core F U) (B : ℝ) : ∃ H Q, Cutoff puncture F U B H Q := by
  obtain ⟨a,ha,hb⟩ := hu.barrier B
  obtain ⟨H,hh,hd⟩ := cut_model hu.smooth ha B
  obtain ⟨R,K,hk⟩ := hu.tail
  refine ⟨H,_,hh,hd,?_,?_,?_⟩
  · refine bound_of_tail hd (R := max R a) (K := K) fun y hy => ?_
    rw [hu.work.same hh ha ((le_max_right _ _).trans_lt hy)]
    exact hk _ ((le_max_left _ _).trans_lt hy)
  · intro x hx
    have hn := cut_low ha hb hx
    exact ⟨norm_pos_iff.mp (ha.trans hn),hu.work.same hh ha hn,cut_out ha hn.le⟩
  · intro x hx h
    exact cut_out ha (le_of_not_gt fun k => h.not_ge (hb x hx k.le))

theorem Core.patch (hu : Core F U) (hx : x ≠ 0) (p : X) : Patch puncture F (x,p) := by
  obtain ⟨H,Q,c⟩ := hu.cutoff (kinetic p + U x + 1)
  exact c.patch hx (lt_add_one _)

/-- Every nonzero initial position and arbitrary initial velocity admit
a unique entire collision-free motion. -/
theorem Core.launch (hu : Core F U) (hx : x ≠ 0) (p : X) :
    ∃ q v, q 0 = x ∧ v 0 = p ∧ Clear puncture F q v ∧
      ∀ r w, r 0 = x → w 0 = p → Clear puncture F r w → ∀ t, q t = r t ∧ v t = w t :=
  (hu.patch hx p).launch

assert_kernel_only cut_low
assert_kernel_only Cutoff.matches
assert_kernel_only Cutoff.patch
assert_kernel_only Core.cutoff
assert_kernel_only Core.patch
assert_kernel_only Core.launch

end TetraStereo.Engine.RingSaddle.Passage.Punctured
end
