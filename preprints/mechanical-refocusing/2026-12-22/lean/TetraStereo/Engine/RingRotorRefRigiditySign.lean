import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityBlock

/-! # A common survey forces a reversal on the projected rival flow -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G : X → X} {U V : X → ℝ} {W : Submodule ℝ X}
  {A T : X →L[ℝ] X} {L : Set ℝ} {τ h ν : ℝ}

open Refocus SpringRange

theorem autonomous (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hv : Work G V) (he : observation F L = observation G L)
    (hw : W = resonantSpace A T L) (x : X) :
    W.orthogonalProjection (G x) = part W G (W.orthogonalProjection x) := by
  have ep : ∀ y, W.starProjection (F y) = A (W.starProjection y) := by
    rw [hw,← quiet_eq_resonantSpace r.symm (subset_closure hl) hn]
    exact r.project_force (subset_closure hl) hn
  have hy : x - W.starProjection x ∈ (resonantSpace A T L)ᗮ := by
    rw [← hw]
    exact W.sub_starProjection_mem_orthogonal x
  have eq := r.hidden_outside hl hn hv he hy (W.starProjection x)
  rw [add_sub_cancel] at eq
  have e := congrArg W.starProjection eq
  simp only [Pi.sub_apply,map_sub,ep,Submodule.starProjection_eq_self_iff.mpr
    (W.starProjection_apply_mem x), sub_right_inj] at e
  exact Subtype.ext e

theorem reversed_project (hw : W = flipSpace A T L) (x y : X)
    (p : ∀ d k, Resonance A T L d k → changesSign L k → ⟪d,y⟫_ℝ = -⟪d,x⟫_ℝ) :
    W.orthogonalProjection y = -W.orthogonalProjection x := by
  have u : W ≤ LinearMap.ker (innerSL ℝ (y+x)).toLinearMap := by
    rw [hw]
    refine Submodule.span_le.mpr ?_
    rintro d ⟨k,hk,c⟩
    change ⟪y+x,d⟫_ℝ = 0
    rw [real_inner_comm,inner_add_right,p d k hk c,neg_add_cancel]
  apply ext_inner_left ℝ
  intro v
  rw [inner_neg_right,Submodule.inner_orthogonalProjection_eq_of_mem_left,
    Submodule.inner_orthogonalProjection_eq_of_mem_left]
  have e : ⟪y+x,v.val⟫_ℝ = 0 := u v.property
  rw [real_inner_comm,inner_add_right] at e
  exact eq_neg_of_add_eq_zero_left e

theorem reversing_phase (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hc : Complete G) (hf : ContDiff ℝ 1 G) (hv : Work G V)
    (he : observation F L = observation G L)
    (hw : W = resonantSpace A T L) (rev : W = flipSpace A T L) (g : grid L τ) :
    (part_complete hc (autonomous r hl hn hv he hw)).atTime τ = fun z => -z := by
  have eq := (r.generated_iff hc hf hv).mp he τ ((g τ).mpr ⟨1,by simp⟩)
  have read (d : X) (k : ℝ) (u : Resonance A T L d k) (c : changesSign L k) :
      Reads F d τ (-1) := by
    have s := (times_iff g k).mp u.times
    have neg := (Real.sin_eq_zero_iff_cos_eq.mp s).resolve_left (by
      intro cos
      have one := (times_iff g (k/2)).mpr ((fixed_iff k τ).mp cos)
      obtain ⟨t,ht,e⟩ := c
      linarith [(fixed_iff k t).mpr (one t ht)])
    rw [← neg]
    exact (r.axis d k u).reads s
  funext z
  rw [part_phase hc hf (autonomous r hl hn hv he hw),← eq]
  have m := r.complete.run ((z.1 : X),(z.2 : X))
  apply Prod.ext
  · have a := reversed_project rev z.1 (r.complete.atTime τ (z.1,z.2)).1 (by
      intro d k u c
      simpa [r.complete.start,Complete.atTime] using read d k u c _ _ m)
    simpa using a
  · have a := reversed_project rev z.2 (r.complete.atTime τ (z.1,z.2)).2 (by
      intro d k u c
      simpa [r.complete.start,Complete.atTime] using (read d k u c).velocity m)
    simpa using a

assert_kernel_only autonomous
assert_kernel_only reversed_project
assert_kernel_only reversing_phase

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
