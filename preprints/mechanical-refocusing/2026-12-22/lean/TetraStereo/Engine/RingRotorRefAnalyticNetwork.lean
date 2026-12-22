import TetraStereo.Engine.RingRotorRefAnalyticFlow
import TetraStereo.Engine.RingRotorAsymptoteNetwork

/-!
# Analytic Newton trajectories for smooth bond networks

The complete phase flow is jointly analytic in time and initial phase.
This gives a single real analytic function on the entire kick line at
each fixed observation time, even at singular endpoint projections.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set
open scoped ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {F : X → X}

namespace Complete

theorem analytic_flow (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) :
    AnalyticOnNhd ℝ (fun z : ℝ × X × X => hc.flow z.2 z.1) univ := by
  have hf : AnalyticOnNhd ℝ (Flight.field F) univ :=
    fun z _ => analyticAt_snd.prod ((ha z.1 (mem_univ _)).comp analyticAt_fst)
  exact AnalyticFlow.joint hf (hc.continuous ha.contDiff) hc.start hc.solves
    (hc.at_add ha.contDiff)

theorem analytic_atTime (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) (h : ℝ) :
    AnalyticOnNhd ℝ (hc.atTime h) univ :=
  fun z _ => (hc.analytic_flow ha (h,z) (mem_univ _)).comp₂
    (f := fun _ => h) (g := id) analyticAt_const analyticAt_id

theorem analytic_kick (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ)
    (h : ℝ) (x p d : X) :
    AnalyticOnNhd ℝ (fun s : ℝ => hc.atTime h (x,p+s • d)) univ := by
  intro s _
  have hl : AnalyticAt ℝ (fun t : ℝ => (x,p+t • d)) s :=
    analyticAt_const.prod (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  exact (hc.analytic_atTime ha h _ (mem_univ _)).comp hl

theorem analytic_arrive (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ)
    (h : ℝ) (x p d : X) : AnalyticOnNhd ℝ (arrive hc h x p d) univ :=
  fun s hs => analyticAt_fst.comp (hc.analytic_kick ha h x p d s hs)

end Complete

theorem Bond.analytic (e : Bond X Y) : AnalyticOnNhd ℝ e.force univ := by
  have hs : ContDiff ℝ ω e.r := by
    have ha := e.ha
    exact ((e.J.contDiff.norm_sq ℝ).add contDiff_const).sqrt (fun x => by positivity)
  have hf : ContDiff ℝ ω e.force :=
    e.linear.contDiff.add ((contDiff_const.div hs fun x => (e.positive x).ne').smul
      (e.J.adjoint.contDiff.comp e.J.contDiff))
  exact hf.analyticOnNhd

variable {ι : Type} (s : Finset ι) (e : ι → Bond X Y)

theorem network_analytic : AnalyticOnNhd ℝ (∑ i ∈ s, (e i).force) univ :=
  s.analyticOnNhd_sum fun i _ => (e i).analytic

theorem network_analytic_arrive (h : ℝ) (x p d : X) :
    AnalyticOnNhd ℝ (arrive (network s e).complete h x p d) univ :=
  (network s e).complete.analytic_arrive (network_analytic s e) h x p d

assert_kernel_only Complete.analytic_flow
assert_kernel_only Complete.analytic_atTime
assert_kernel_only Complete.analytic_kick
assert_kernel_only Complete.analytic_arrive
assert_kernel_only Bond.analytic
assert_kernel_only network_analytic
assert_kernel_only network_analytic_arrive

end TetraStereo.Engine.RingSaddle.Passage
end
