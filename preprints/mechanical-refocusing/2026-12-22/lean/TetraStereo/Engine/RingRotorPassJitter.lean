import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassFlow

/-!
# Two observed legs can approximate any displacement
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


/-- Durations have arbitrarily small nonzero separations. They need
not approach zero and there need not be an interval of durations. -/
def Jitter (L : Set ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a ∈ L, ∃ b ∈ L, a < b ∧ b-a < δ

/-- The segment of duration b-a shares an endpoint with two segments
of durations a and b. The survey need not label their times. -/
def Join (S : Spectrum X) (x y : X) : Prop :=
  ∃ z, Edge S x z ∧ Edge S y z

theorem Motion.join (h : Motion F q v) {a b : ℝ} (ha : a ∈ L) (hb : b ∈ L) :
    Join (travel F L) (q 0) (q (b-a)) := by
  refine ⟨q b,⟨_,q,v,b,h,hb,rfl,rfl,rfl⟩,_,_,_,a,h.shift (b-a),ha,by simp,?_,rfl⟩
  simp

/-- Quantitative finite-speed version. The two endpoints can be joined
via a shared future at this fixed pair of durations to within B (b-a)²
of any target in a bounded ball. The required launch speed is explicit. -/
theorem aim (hc : Complete F) {a b B R : ℝ} (ha : a ∈ L) (hb : b ∈ L) (ht : a < b)
    (hB : 0 ≤ B) (hf : ∀ z, ‖z-x‖ < R → ‖F z‖ ≤ B)
    (hs : ‖y-x‖ + B*(b-a)*(b-a) < R) :
    ∃ q v, Motion F q v ∧ q 0 = x ∧ v 0 = (b-a)⁻¹ • (y-x) ∧
      Join (travel F L) x (q (b-a)) ∧ ‖q (b-a)-y‖ ≤ B*(b-a)*(b-a) := by
  have hp := sub_pos.mpr ht
  obtain ⟨q,v,hq,hv,h⟩ := hc x ((b-a)⁻¹ • (y-x))
  have hu : ‖v 0‖ * (b-a) = ‖y-x‖ := by
    rw [hv,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,mul_comm,
      ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have he : ∀ z, ‖z-q 0‖ < R → ‖F z‖ ≤ B := hq.symm ▸ hf
  have hrun := h.segment (b-a)
  have hi := Flight.initial_tube hrun le_rfl hB he (by rw [add_mul,hu]; exact hs)
  have endpt := Flight.ballistic hrun hB (fun t ht => he _ (hi _ ht))
    (right_mem_Icc.mpr hp.le)
  rw [hq,hv,smul_inv_smul₀ hp.ne',add_sub_cancel] at endpt
  exact ⟨q,v,h,hq,hv,hq ▸ h.join ha hb,endpt⟩

/-- Even very late observation pairs suffice. The set of two-edge
destinations is dense for every starting point. -/
theorem Jitter.dense [FiniteDimensional ℝ X] (hl : Jitter L) (hc : Complete F)
    (hf : Continuous F) (x : X) : Dense {y | Join (travel F L) x y} := by
  intro y
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let R := ‖y-x‖ + ε
  obtain ⟨C,hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hf.continuousOn
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hnear : ∀ z, ‖z-x‖ < R → ‖F z‖ ≤ B := by
    intro z hz
    exact (hC z (by rw [Metric.mem_closedBall,dist_eq_norm]; exact hz.le)).trans (le_max_left _ _)
  have hcont : Continuous (fun t : ℝ => B*t*t) := by fun_prop
  obtain ⟨δ,hδ,hr⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  obtain ⟨a,ha,b,hb,lt,hlt⟩ := hl δ hδ
  have he := hr (x := b-a) (by simpa [Real.dist_eq,abs_of_pos (sub_pos.mpr lt)] using hlt)
  simp only [Real.dist_eq,mul_zero,sub_zero] at he
  have he' := (le_abs_self _).trans_lt he
  obtain ⟨q,v,_,_,_,e,hd⟩ := aim (x := x) (y := y) hc ha hb lt hB hnear
    (add_lt_add_right he' _)
  exact ⟨q (b-a),e,by rw [dist_comm,dist_eq_norm]; exact hd.trans_lt he'⟩


assert_kernel_only Motion.join
assert_kernel_only aim
assert_kernel_only Jitter.dense

end TetraStereo.Engine.RingSaddle.Passage
end
