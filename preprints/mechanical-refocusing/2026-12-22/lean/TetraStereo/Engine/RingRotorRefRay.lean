import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPatch
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Divided kicks and the first variation at the origin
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

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

open MeasureTheory
variable {s : ℝ}


/-- The divided response has a continuous extension to zero amplitude.
We use the integral of the derivative so no value at zero is guessed. -/
def divided (hc : Complete F) (d : X) (s t : ℝ) : X :=
  ∫ a in (0:ℝ)..1, verticalBlock hc t (0,(a*s) • d) d

theorem continuous_vertical (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) (d : X) :
    Continuous (fun z : ℝ × X × X => verticalBlock hc z.1 z.2 d) := by
  have hq : ContDiff ℝ 1 (Function.uncurry (fun z : ℝ × X × X => hc.atTime z.1)) :=
    (show ContDiff ℝ 1 (fun z : ℝ × X × X => hc.flow z.2 z.1) from
      hc.analytic_flow ha |>.contDiff).comp
      (show ContDiff ℝ 1 (fun w : (ℝ × X × X) × X × X => (w.1.1,w.2)) by fun_prop)
  have hh := hq.fderiv (show ContDiff ℝ 0 (Prod.snd : ℝ × X × X → X × X) by fun_prop)
    (by simp)
  exact (hh.continuous.clm_apply (continuous_const (y := ((0:X),d)))).fst

theorem continuous_divided (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) (d : X) :
    Continuous (Function.uncurry (divided hc d)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z : ℝ × ℝ => fun a => verticalBlock hc z.2 (0,(a*z.1) • d) d)
  exact (continuous_vertical hc ha d).comp
    (show Continuous (fun z : (ℝ × ℝ) × ℝ => (z.1.2,(0:X),(z.2*z.1.1) • d)) by fun_prop)

theorem divided_zero (hc : Complete F) (d : X) (t : ℝ) :
    divided hc d 0 t = verticalBlock hc t (0,0) d := by
  simp [divided,intervalIntegral.integral_const]

theorem divided_exact (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) (hx : F 0 = 0)
    (d : X) (s t : ℝ) : (hc.atTime t (0,s • d)).1 = s • divided hc d s t := by
  have hf : ContDiff ℝ 1 F := ha.contDiff
  have hg : Continuous (fun a : ℝ => s • verticalBlock hc t (0,(a*s) • d) d) :=
    continuous_const.smul ((continuous_vertical hc ha d).comp
      (show Continuous (fun a : ℝ => (t,(0:X),(a*s) • d)) by fun_prop))
  have he (a : ℝ) : HasDerivAt (arrive hc t 0 0 (s • d))
      (s • verticalBlock hc t (0,(a*s) • d) d) a := by
    simpa only [zero_add,smul_smul,map_smul] using derivative_arrive hc hf t 0 0 (s • d) a
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => he a) (hg.intervalIntegrable (0:ℝ) 1)
  simpa [arrive,still hc hf hx,intervalIntegral.integral_smul,divided] using eq.symm

assert_kernel_only continuous_vertical
assert_kernel_only continuous_divided
assert_kernel_only divided_zero
assert_kernel_only divided_exact

end TetraStereo.Engine.RingSaddle.Passage
end
