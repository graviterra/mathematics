import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionFirst

/-!
# A third derivative detects the force coefficient when the first one cannot
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t : ℝ} {hc : Complete F} {hg : Complete G}
  {x y p d : X} {z : X × X} {n : ℕ}
  {A T P H K S : X →L[ℝ] X} {M N : ℝ → X → X}
  {Q R : X × X → X}

open scoped PositionCLM
namespace Position

variable {J : ℝ → X × X →L[ℝ] X}
  {B : ℝ → X × X →L[ℝ] X × X →L[ℝ] X}
  {C : ℝ → X × X →L[ℝ] X × X →L[ℝ] X × X →L[ℝ] X}
  {a b : ℝ → X × X} {u v : X × X}

omit [FiniteDimensional ℝ X] in
private theorem split_second (s : ℝ) (hs : s ≠ 0) :
    s⁻¹ * jetDOmega (J s) (B s) (C s) (s • a s) (b s) 0 u v =
    jetDOmega (J s) (B s) (C s) (a s) 0 0 u v -
    ⟪s⁻¹ • B s v v,J s (b s)⟫_ℝ - ⟪s⁻¹ • J s v,B s v (b s)⟫_ℝ := by
  simp only [jetDOmega,jetN,jetT,map_smul,map_zero,add_zero,inner_add_right,
    real_inner_smul_right,real_inner_smul_left]
  field_simp
  ring

omit [FiniteDimensional ℝ X] in
private theorem ratio_zero {g : ℝ → X} (hd : DifferentiableAt ℝ g 0)
    (h : g 0 = 0) :
    Tendsto (fun s : ℝ => s⁻¹ • g s) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
  simpa only [zero_add,h,sub_zero] using hd.hasDerivAt.tendsto_slope_zero

omit [FiniteDimensional ℝ X] in
private theorem limit_third (hJ : Differentiable ℝ J) (hB : Differentiable ℝ B)
    (hC : Continuous C) (ha : Continuous a) (hb : Continuous b)
    (hb₀ : B 0 = 0) (hv : J 0 v = 0) (hw : J 0 (b 0) = 0)
    (h : Tendsto (fun s : ℝ =>
      s⁻¹ * jetDOmega (J s) (B s) (C s) (s • a s) (b s) 0 u v) (𝓝[≠] 0) (𝓝 0)) :
    ⟪J 0 u,C 0 v v (a 0)⟫_ℝ = 0 := by
  have hj := hJ.continuous
  have hp := hB.continuous
  have c : Continuous (fun s => jetDOmega (J s) (B s) (C s) (a s) 0 0 u v) := by
    unfold jetDOmega jetN jetT
    fun_prop
  have c₁ : Continuous (fun s => J s (b s)) := hj.clm_apply hb
  have c₂ : Continuous (fun s => B s v (b s)) := (hp.clm_apply continuous_const).clm_apply hb
  have r₁ := ratio_zero (g := fun s => B s v v) (by fun_prop) (by simp [hb₀])
  have r₂ := ratio_zero (g := fun s => J s v) (by fun_prop) hv
  have l₁ := r₁.inner (𝕜 := ℝ) (c₁.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  have l₂ := r₂.inner (𝕜 := ℝ) (c₂.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  have L := ((c.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.sub l₁).sub l₂
  have e := tendsto_nhds_unique L (h.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact split_second s hs))
  simpa [jetDOmega,jetT,jetN,hb₀,hv,hw] using e

variable {D : ℝ → X → X}

omit [FiniteDimensional ℝ X] in
/-- In a direction with zero first response, the differentiated identity
detects the pure vertical third derivative. No inverse of DₚQ is used. -/
theorem Tests.third (h : Tests Q D) (aq : ContDiff ℝ ∞ Q)
    (hd : ContDiff ℝ 1 (Function.uncurry D)) (hb : fderiv ℝ (fderiv ℝ Q) 0 = 0)
    (hs : Function.Surjective (fderiv ℝ Q 0)) (x : X) (he : fderiv ℝ Q 0 (0,D 0 x) = 0) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) 0 (0,D 0 x) (0,D 0 x) (0,D 0 x) = 0 := by
  let z := fun s : ℝ => (s • x,(0:X))
  have hz : Differentiable ℝ z := by unfold z; fun_prop
  have h₀ : z 0 = 0 := by simp [z]
  have da := (contDiff_infty_iff_fderiv.mp aq).2
  have db := (contDiff_infty_iff_fderiv.mp da).2
  have dc := (contDiff_infty_iff_fderiv.mp db).2
  let d := D 0 x
  let v := ((0:X),d)
  obtain ⟨u,hu⟩ := hs (fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) 0 v v v)
  have a : Continuous (fun s => ((0:X),D s x)) :=
    continuous_const.prodMk (hd.continuous.comp (continuous_id'.prodMk continuous_const))
  have b : Continuous (fun s => ((0:X),fderiv ℝ (D s) x u.1)) :=
    continuous_const.prodMk (scaled_continuous hd x u.1)
  have k := limit_third (u := u) (v := v) ((da.differentiable (by decide)).comp hz)
    ((db.differentiable (by decide)).comp hz) (dc.continuous.comp hz.continuous) a b
    (by rw [Function.comp_apply,h₀,hb]) (by rw [Function.comp_apply,h₀]; exact he)
    (by rw [Function.comp_apply,h₀]; exact h.derivative aq hd x u.1) (h x u d).2
  simp only [Function.comp_apply,h₀,hu] at k
  exact inner_self_eq_zero.mp k

end Position

assert_kernel_only Position.Tests.third

end TetraStereo.Engine.RingSaddle.Passage
end
