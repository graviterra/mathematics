import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRoutePeriodFlow
import TetraStereo.Engine.RingRotorRefGronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Appending the Lagrangian integral to a Newton flow
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter Census
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F : X → X} {V : X → ℝ} {τ : ℝ}

def lag (V : X → ℝ) (z : X × X) := kinetic z.2 - V z.1

def action (hc : Complete F) (V : X → ℝ) (z : X × X) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, lag V (hc.flow z s)

def lift (hc : Complete F) (V : X → ℝ) (z : (X × X) × ℝ) (t : ℝ) :=
  (hc.flow z.1 t,z.2 + action hc V z.1 t)

def field (F : X → X) (V : X → ℝ) (z : (X × X) × ℝ) := (Flight.field F z.1,lag V z.1)

omit [FiniteDimensional ℝ X] in
theorem lag_smooth (hf : ContDiff ℝ 1 F) (hw : Work F V) : ContDiff ℝ 1 (lag V) := by
  have c : ContDiff ℝ 1 V := by
    apply contDiff_one_iff_fderiv.mpr
    have eq : fderiv ℝ V = fun x => innerSL ℝ (-F x) := funext (fun x => (hw x).fderiv)
    let I : X →L[ℝ] X →L[ℝ] ℝ := innerSL ℝ
    exact ⟨hw.diff,by rw [eq]; exact I.continuous.comp hf.continuous.neg⟩
  exact ((contDiff_snd.norm_sq ℝ).div_const 2).sub (c.comp contDiff_fst)

omit [FiniteDimensional ℝ X] in
theorem field_smooth (hf : ContDiff ℝ 1 F) (hw : Work F V) :
    ContDiff ℝ 1 (field F V) := by
  have a : ContDiff ℝ 1 (Flight.field F) := by unfold Flight.field; fun_prop
  exact (a.comp contDiff_fst).prodMk ((lag_smooth hf hw).comp contDiff_fst)

omit [FiniteDimensional ℝ X] in
theorem lift_start (hc : Complete F) (V : X → ℝ) (z : (X × X) × ℝ) :
    lift hc V z 0 = z := by simp [lift,action,hc.start]

theorem lift_cont (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V) :
    Continuous (Function.uncurry (lift hc V)) := by
  have a : Continuous (fun z : ((X × X) × ℝ) × ℝ => hc.flow z.1.1 z.2) :=
    (hc.continuous hf).comp (continuous_snd.prodMk continuous_fst.fst)
  refine a.prodMk (continuous_fst.snd.add ?_)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : ((X × X) × ℝ) × ℝ => fun t => lag V (hc.flow z.1.1 t))
    ((lag_smooth hf hw).continuous.comp
      ((hc.continuous hf).comp (continuous_snd.prodMk continuous_fst.fst.fst))) continuous_snd

omit [FiniteDimensional ℝ X] in
theorem lift_run (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (z : (X × X) × ℝ) (t : ℝ) :
    HasDerivAt (lift hc V z) (field F V (lift hc V z t)) t := by
  have c : Continuous (fun s => lag V (hc.flow z.1 s)) :=
    (lag_smooth hf hw).continuous.comp
      (continuous_iff_continuousAt.mpr (fun s => (hc.solves z.1 s).continuousAt))
  exact (hc.solves z.1 t).prodMk ((intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable 0 t) c.aestronglyMeasurable.stronglyMeasurableAtFilter
    c.continuousAt).const_add z.2)

assert_kernel_only lag
assert_kernel_only action
assert_kernel_only lift
assert_kernel_only field
assert_kernel_only lag_smooth
assert_kernel_only field_smooth
assert_kernel_only lift_start
assert_kernel_only lift_cont
assert_kernel_only lift_run



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
