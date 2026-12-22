import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalQuantitative
import TetraStereo.Engine.RingRotorRefModalGraph
import TetraStereo.Engine.RingRotorRefTransportEnd

/-! # Analytic dependence of complete mechanical flows on auxiliary parameters -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {g : Z → X → X}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem fixed_parameter (a : ContDiff ℝ ω (Function.uncurry g)) (z : Z) :
    ContDiff ℝ ω (g z) :=
  a.comp (contDiff_const.prodMk contDiff_id)

theorem family (a : ContDiff ℝ ω (Function.uncurry g)) (c : ∀ z, Complete (g z)) (t : ℝ) :
    AnalyticOnNhd ℝ (fun p : Z × X × X => (c p.1).atTime t p.2) univ := by
  let E := Z × X × X
  let f := fun p : E => ((0:Z),p.2.2,g p.1 p.2.1)
  let b := fun p : ℝ × E => (p.2.1,(c p.2.1).flow p.2.2 p.1)
  have df : ContDiff ℝ ω f :=
    contDiff_const.prodMk ((contDiff_snd.comp contDiff_snd).prodMk
      (a.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))
  have st (x : E) : b (0,x) = x := by simp [b,Complete.start]
  have ds (x : E) (t : ℝ) : HasDerivAt (fun s => b (s,x)) (f (b (t,x))) t :=
    (hasDerivAt_const t x.1).prodMk ((c x.1).solves x.2 t)
  have co : Continuous b := by
    let B := fun z : ℝ × E => ((0:ℝ),z.1 • f z.2)
    have dB : ContDiff ℝ 1 B := contDiff_const.prodMk
      (contDiff_fst.smul ((df.of_le (by simp)).comp contDiff_snd))
    let w := fun (z : ℝ × E) (r : ℝ) => (z.1,b (z.1*r,z.2))
    have dw (z : ℝ × E) (s : ℝ) : HasDerivAt (w z) (B (w z s)) s := by
      have hd : HasDerivAt (fun r => z.1*r) z.1 s := by
        simpa using (hasDerivAt_id' s).const_mul z.1
      exact (hasDerivAt_const s z.1).prodMk ((ds _ _).scomp s hd)
    have hi : Continuous (fun z => w z 0) := by
      simp only [w,mul_zero,st]
      exact continuous_id
    simpa only [w,mul_one] using (joint dB dw hi).snd
  have hs (s t : ℝ) (x : E) : b (s+t,x) = b (t,b (s,x)) := by
    refine Prod.ext rfl ?_
    exact (c x.1).at_add ((fixed_parameter a _).of_le (by simp)) s t x.2
  have h := AnalyticFlow.joint df.analyticOnNhd co st ds hs
  intro x _
  exact analyticAt_snd.comp ((h (t,x) (mem_univ _)).comp₂
    (f := fun _ => t) (g := id) analyticAt_const analyticAt_id)

assert_kernel_only family
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
