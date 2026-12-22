import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCover
import TetraStereo.Engine.RingRotorRefAnalyticNetwork
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Seeing a direction inside any open velocity window
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}


theorem derivative_arrive (hc : Complete F) (hd : ContDiff ℝ 1 F) (h : ℝ)
    (x p d : X) (s : ℝ) : HasDerivAt (arrive hc h x p d)
    (verticalBlock hc h (x,p+s • d) d) s := by
  have ds : HasDerivAt (fun t : ℝ => (x,p+t • d)) (0,d) s := by
    simpa using (hasDerivAt_const s x).prodMk
      (((hasDerivAt_id' s).smul_const d).const_add p)
  exact ((Census.linearization hc hd (x,p+s • d)).2 h).hasFDerivAt.fst.comp_hasDerivAt s ds

/-- If no arbitrarily small perturbation has a response, then the whole
analytic kick line has a constant arrival. -/
theorem constant_line (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ)
    (hf : ∀ᶠ u in 𝓝 p, verticalBlock hc h (x,u) d = 0) :
    ∀ s, arrive hc h x p d s = arrive hc h x p d 0 := by
  let f := arrive hc h x p d
  have ht : Tendsto (fun s : ℝ => p+s • d) (𝓝 0) (𝓝 p) := by
    simpa [ContinuousAt] using (show Continuous (fun s : ℝ => p+s • d) by fun_prop).continuousAt (x := 0)
  obtain ⟨r,hr,hz⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hf)
  have hv : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with s hs
    apply Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
      (f := f) (fun u _ => (derivative_arrive hc ha.contDiff h x p d u).differentiableAt.differentiableWithinAt)
      _ hs (Metric.mem_ball_self hr)
    exact fun u hu => (derivative_arrive hc ha.contDiff h x p d u).deriv.trans (hz hu)
  exact congrFun ((hc.analytic_arrive ha h x p d).eq_of_eventuallyEq
    (fun _ _ => analyticAt_const) hv)

theorem sees_in_window (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ)
    (hs : ¬ ∀ s, arrive hc h x p d s = arrive hc h x p d 0)
    {P : X → Prop} (ho : ∀ᶠ u in 𝓝 p, P u) :
    ∃ u, verticalBlock hc h (x,u) d ≠ 0 ∧ P u := by
  by_contra! hno
  exact hs (constant_line hc ha (ho.mono fun u hu => by_contra fun hn => hno u hn hu))

assert_kernel_only derivative_arrive
assert_kernel_only constant_line
assert_kernel_only sees_in_window

end TetraStereo.Engine.RingSaddle.Passage
end
