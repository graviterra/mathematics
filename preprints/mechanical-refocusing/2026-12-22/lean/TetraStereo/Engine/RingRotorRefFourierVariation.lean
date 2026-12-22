import Mathlib.Analysis.Calculus.ParametricIntegral
import TetraStereo.Engine.RingRotorRefFourierIntegral

/-!
# Variation of the cubic coefficient under a velocity perturbation
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F G : X → X} {P : X →L[ℝ] X} {C : X × X → X × X} {N : ℝ → X → X}
  {h : ℝ}

open MeasureTheory

private theorem integrated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → ℝ → E} (hh : 0 ≤ h)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ s t, HasDerivAt (fun a => f a t) (g s t) s) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..h, f s t) (∫ t in (0:ℝ)..h, g 0 t) 0 := by
  simp only [intervalIntegral.integral_of_le hh]
  have a (s : ℝ) : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id')
  have b : Continuous (g 0) := hg.comp (continuous_const.prodMk continuous_id')
  obtain ⟨M,hm⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := h))).exists_bound_of_continuousOn hg.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc 0 h)) (F := f) (F' := g) (bound := fun _ => M)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun s => (a s).aestronglyMeasurable)
    ((a 0).integrableOn_Icc.mono_set Ioc_subset_Icc_self) b.aestronglyMeasurable ?_
    (integrable_const M) (Eventually.of_forall fun t s _ => hd s t)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact fun s hs => hm (s,t) ⟨hs,Ioc_subset_Icc_self ht⟩

theorem cubic_deriv {V : ℝ → (X × X) →L[ℝ] X × X} {g : X → X}
    (hv : Continuous V) (hg : ContDiff ℝ 1 g) (hh : 0 ≤ h)
    (hc : Differentiable ℝ C)
    (e : ∀ z, C z = ∫ t in (0:ℝ)..h, V (h-t) (0,g (V t z).1)) (z w : X × X) :
    fderiv ℝ C z w =
      ∫ t in (0:ℝ)..h, V (h-t) (0,fderiv ℝ g (V t z).1 (V t w).1) := by
  let x := fun (s t : ℝ) => (V t (z+s • w)).1
  let f := fun s t => V (h-t) (0,g (x s t))
  let d := fun s t => V (h-t) (0,fderiv ℝ g (x s t) (V t w).1)
  have a : Continuous (Function.uncurry x) :=
    ((hv.comp continuous_snd).clm_apply
      (continuous_const.add (continuous_fst.smul continuous_const))).fst
  have b : Continuous (fun p : ℝ × ℝ => V (h-p.2)) :=
    hv.comp (continuous_const.sub continuous_snd)
  have j : Continuous (Function.uncurry f) :=
    b.clm_apply (continuous_const.prodMk (hg.continuous.comp a))
  have k : Continuous (Function.uncurry d) :=
    b.clm_apply (continuous_const.prodMk (((hg.continuous_fderiv one_ne_zero).comp a).clm_apply
      (((hv.comp continuous_snd).clm_apply continuous_const).fst)))
  have u (s : ℝ) : HasDerivAt (fun a : ℝ => z+a • w) w s := by
    simpa using ((hasDerivAt_id' s).smul_const w).const_add z
  have l (s t : ℝ) : HasDerivAt (fun a => f a t) (d s t) s :=
    (V (h-t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s (0:X)).prodMk
      ((hg.differentiable one_ne_zero (x s t)).hasFDerivAt.comp_hasDerivAt s
        (((V t).hasFDerivAt.comp_hasDerivAt s (u s)).fst)))
  have r := (hc z).hasFDerivAt.comp_hasDerivAt_of_eq 0 (u 0) (by simp)
  simp only [Function.comp_def,e] at r
  simpa only [d,x,zero_smul,add_zero] using r.unique (integrated hh j k l)

assert_kernel_only cubic_deriv
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
