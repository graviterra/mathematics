import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefExpansion

/-!
# The cubic coefficient at a resonant launch is a signed integral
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

variable {P : X →L[ℝ] X} {N : ℝ → X → X}


/-- Integral coefficient of the observed displacement. The definition
makes sense at zero launch amplitude. -/
def coefficient3 (hc : Complete F) (h : ℝ) (e : X) (w : ℝ → X)
    (N : ℝ → X → X) (s : ℝ) :=
  ∫ t in (0:ℝ)..h, ⟪w t,N s (divided hc e s t)⟫_ℝ

theorem Cubic.coefficient_continuous (c : Cubic F P A T N)
    (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) (mw : Motion P w u) (h : ℝ) :
    Continuous (coefficient3 hc h (u 0) w N) := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (mw.position t).continuousAt
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t => ⟪w t,N s (divided hc (u 0) s t)⟫_ℝ)
  exact (cw.comp continuous_snd).inner
    (c.regular.comp (continuous_fst.prodMk (continuous_divided hc ha _)))

theorem Cubic.coefficient_zero (c : Cubic F P A T N)
    (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ)
    (mw : Motion P w u) (hw : w 0 = 0) (h : ℝ) :
    coefficient3 hc h (u 0) w N 0 = ∫ t in (0:ℝ)..h, ⟪w t,N 0 (w t)⟫_ℝ := by
  unfold coefficient3
  apply intervalIntegral.integral_congr
  intro t _
  simp only [divided_linear hc ha c.still mw hw (c.derivative ha.contDiff)]

omit [FiniteDimensional ℝ X] in
theorem probe_balance (hp : P.toLinearMap.IsSymmetric) (hf : Continuous F) (hh : 0 ≤ h)
    (mw : Motion P w u) (hw : w 0 = 0) (he : w h = 0)
    (mq : Motion F q v) (hq : q 0 = 0) :
    ⟪u h,q h⟫_ℝ = ∫ t in (0:ℝ)..h, ⟪w t,P (q t)-F (q t)⟫_ℝ := by
  let W := fun t => ⟪u t,q t⟫_ℝ - ⟪w t,v t⟫_ℝ
  have dw (t : ℝ) : HasDerivAt W ⟪w t,P (q t)-F (q t)⟫_ℝ t := by
    convert ((mw.velocity t).inner ℝ (mq.position t)).sub
      ((mw.position t).inner ℝ (mq.velocity t)) using 1
    have e : ⟪P (w t),q t⟫_ℝ = ⟪w t,P (q t)⟫_ℝ := hp _ _
    rw [e,inner_sub_right]
    ring
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (mw.position t).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (mq.position t).continuousAt
  have cg : Continuous (fun t => ⟪w t,P (q t)-F (q t)⟫_ℝ) :=
    cw.inner ((P.continuous.comp cq).sub (hf.comp cq))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dw t)
    (cg.continuousOn.intervalIntegrable_of_Icc hh)]
  simp [W,hw,he,hq]

assert_kernel_only Cubic.coefficient_continuous
assert_kernel_only Cubic.coefficient_zero
assert_kernel_only probe_balance

end TetraStereo.Engine.RingSaddle.Passage
end
