import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefLine
import TetraStereo.Engine.RingRotorRefPatch
import TetraStereo.Engine.RingRotorRefBinary

/-!
# Local accessibility from a single admissible return

A split analytic reference with no quiet mode at the lag can vary every
missing direction. The admissible reverse launch need only have a neighborhood
of admissible trips. The proof requires no full-rank hypothesis on the launch.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F : X → X} {U : X → ℝ} {h : ℝ} {x p d : X} {R : X → X → Prop}
  {A T : X →L[ℝ] X}

/-- Constancy along one whole kick line at one source forces a quiet mode. -/
theorem Refocus.Split.quiet_of_flat (r : Split F U A T) (hh : 0 < h)
    (he : ∀ s, arrive r.complete h x p d s = arrive r.complete h x p d 0) :
    d ∈ quiet A T {h} := by
  obtain ⟨_,_,_,o,g⟩ := r.tail
  obtain ⟨w,u,hw,hu,mw⟩ := linear_response A d
  refine ⟨w,u,hw,hu,mw,?_⟩
  intro t ht
  rw [mem_singleton_iff.mp ht,abs_of_pos hh]
  by_contra bad
  have test (e : w h = 0) : ∃ s ∈ Icc 0 h, T (w s) ≠ 0 := by
    by_contra! no
    exact bad ⟨e,no⟩
  obtain ⟨ε,hε,hg⟩ := g.gap o r.complete r.regular.continuous hh mw hw test x p
  obtain ⟨s,hs⟩ := hg.exists
  rw [hu,he (-s),he s,sub_self,norm_zero] at hs
  exact hs.not_ge hε.le

/-- An open patch of reverse launches at a single velocity suffices. -/
theorem Refocus.Split.spans_of_window (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥)
    (ho : ∀ᶠ z in 𝓝 (rev (r.complete.atTime h (x,p))), R z.1 (r.complete.atTime h z).1) :
    Spans r.complete h R x := by
  have hc : Continuous (fun u : X => rev (r.complete.atTime h (x,u))) := by
    have ht := (r.complete.at_continuous r.regular h).comp
      (show Continuous (fun u : X => (x,u)) by fun_prop)
    exact ht.fst.prodMk ht.snd.neg
  intro d hd
  refine sees_in_window r.complete ha (p := p) ?_
    (hc.continuousAt.eventually ho.eventually_nhds)
  intro he
  have hm := r.quiet_of_flat hh he
  rw [hq,Submodule.mem_bot] at hm
  exact hd hm

/-- Use all columns of the first return before adding single columns. -/
theorem Charts.first_return {hc : Complete F} (hd : ContDiff ℝ 1 F)
    (ho : ∀ᶠ z in 𝓝 (rev (hc.atTime h (x,p))), R z.1 (hc.atTime h z).1) :
    Charts R x 1 (verticalBlock hc h (rev (hc.atTime h (x,p)))) := by
  let z := rev (hc.atTime h (x,p))
  let W (v : X) := (z.1,z.2+v)
  have hw : W 0 = z := by simp [W]
  have dw : HasStrictFDerivAt W (ContinuousLinearMap.inr ℝ X X) 0 :=
    (hasStrictFDerivAt_const z.1 (0:X)).prodMk
      ((hasStrictFDerivAt_id (𝕜 := ℝ) (0:X)).const_add z.2)
  have hr : (hc.atTime h z).1 = x := congrArg Prod.fst (Census.reversible hc hd h (x,p))
  refine ⟨fun v => (hc.atTime h (W v)).1,by change (hc.atTime h (W 0)).1 = x; rwa [hw],?_,?_⟩
  · have df := (((Census.linearization hc hd (W 0)).2 h).comp (0:X) dw).fst
    rw [hw] at df
    exact df
  · have hz : R z.1 x := hr ▸ ho.self_of_nhds
    have hv : ∀ᶠ z' in 𝓝 (W 0), R z'.1 (hc.atTime h z').1 := by rwa [hw]
    exact (dw.hasFDerivAt.continuousAt.eventually hv).mono fun _ e => Route.stay.via hz e

/-- One initial return and at most one further pair per residual kernel
dimension. The dimension bound still applies if the first derivative is zero. -/
theorem Refocus.Split.reaches_of_window (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥)
    (ho : ∀ᶠ z in 𝓝 (rev (r.complete.atTime h (x,p))), R z.1 (r.complete.atTime h z).1) :
    Reaches R x (min (Module.finrank ℝ X)
      (1 + Module.finrank ℝ (verticalBlock r.complete h (rev (r.complete.atTime h (x,p)))).ker)) := by
  have hs := r.spans_of_window ha hh hq ho
  rcases min_choice (Module.finrank ℝ X)
      (1 + Module.finrank ℝ (verticalBlock r.complete h (rev (r.complete.atTime h (x,p)))).ker)
      with he|he <;> rw [he]
  · exact hs.reaches r.regular r.work
  · exact hs.finish r.regular r.work _ (Charts.first_return r.regular ho) le_rfl

assert_kernel_only Refocus.Split.quiet_of_flat
assert_kernel_only Refocus.Split.spans_of_window
assert_kernel_only Charts.first_return
assert_kernel_only Refocus.Split.reaches_of_window

end TetraStereo.Engine.RingSaddle.Passage
end
