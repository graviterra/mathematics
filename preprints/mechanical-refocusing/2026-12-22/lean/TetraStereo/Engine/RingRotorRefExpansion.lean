import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTangent

/-!
# A local signed cubic law with a prescribed detector kernel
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


/-- A signed first nonlinear term. P is the local linearization, A the
asymptotic one and T the detector. They can be unrelated off ker T. -/
structure Cubic (F : X → X) (P A T : X →L[ℝ] X) (N : ℝ → X → X) : Prop where
  regular : Continuous (Function.uncurry N)
  expands : ∀ s : ℝ, ∀ y : X, F (s • y) = s • P y - (s^3) • N s y
  paired : ∀ x, 0 ≤ ⟪x,N 0 x⟫_ℝ
  strict : ∀ x, ⟪x,N 0 x⟫_ℝ = 0 → T x = 0
  agrees : ∀ x, T x = 0 → P x = A x

omit [FiniteDimensional ℝ X] in
theorem Cubic.still (c : Cubic F P A T N) : F 0 = 0 := by
  simpa using c.expands 0 0

omit [FiniteDimensional ℝ X] in
theorem Cubic.derivative (c : Cubic F P A T N) (hf : ContDiff ℝ 1 F) :
    fderiv ℝ F 0 = P := by
  ext y
  have he : HasDerivAt (fun s : ℝ => F (s • y)) (P y) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun a : ℝ => P y - (a^2) • N a y) :=
      continuous_const.sub ((continuous_id'.pow 2).smul
        (c.regular.comp (continuous_id'.prodMk continuous_const)))
    have ht : Tendsto (fun a : ℝ => P y - (a^2) • N a y) (𝓝[≠] 0) (𝓝 (P y)) := by
      simpa using hc.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [zero_add,zero_smul,c.still,sub_zero,c.expands,smul_sub,inv_smul_smul₀ hs',
      smul_smul,show s⁻¹ * s ^ 3 = s^2 by field_simp]
  have hy : HasDerivAt (fun s : ℝ => s • y) y 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const y
  exact ((hf.differentiable one_ne_zero 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hy
    (by simp)).unique he

omit [FiniteDimensional ℝ X] in
/-- A nonzero detector signal on the linear path gives a strictly
positive coefficient, without cancellations between bonds or times. -/
theorem Cubic.integral_positive (c : Cubic F P A T N)
    (mw : Motion P w u) (hh : 0 < h)
    (hn : ∃ t ∈ Icc 0 h, T (w t) ≠ 0) :
    0 < ∫ t in (0:ℝ)..h, ⟪w t,N 0 (w t)⟫_ℝ := by
  obtain ⟨t,ht,he⟩ := hn
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (mw.position t).continuousAt
  have hp := lt_of_le_of_ne (c.paired (w t)) (fun hz => he (c.strict _ hz.symm))
  have hn' : Continuous (fun t => ⟪w t,N 0 (w t)⟫_ℝ) :=
    cw.inner (c.regular.comp (continuous_const.prodMk cw))
  exact intervalIntegral.integral_pos hh hn'.continuousOn (fun t _ => c.paired (w t)) ⟨t,ht,hp⟩

assert_kernel_only Cubic.still
assert_kernel_only Cubic.derivative
assert_kernel_only Cubic.integral_positive

end TetraStereo.Engine.RingSaddle.Passage
end
