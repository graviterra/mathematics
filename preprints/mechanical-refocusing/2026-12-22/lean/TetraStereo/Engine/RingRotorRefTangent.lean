import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRay

/-!
# The first variations used as probes for the cubic response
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


theorem divided_linear (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) (hx : F 0 = 0)
    (mw : Motion A w u) (hw : w 0 = 0) (hd : fderiv ℝ F 0 = A) (t : ℝ) :
    divided hc (u 0) 0 t = w t := by
  have hf : ContDiff ℝ 1 F := ha.contDiff
  have hv := (Census.linearization hc hf (0,0)).1
  let Z := fun t => Census.jacobian hc (0,0) t (0,u 0)
  have hz : Motion A (fun t => (Z t).1) (fun t => (Z t).2) := by
    refine ⟨hv.velocity hf _,fun a => ?_⟩
    have he := hv.acceleration hf (0,u 0) a
    rw [show hc.flow (0,0) a = (0,0) from still hc hf hx a] at he
    exact hd ▸ he
  rw [divided_zero]
  exact (hz.unique A.contDiff mw (by simp [Z,hv.start,hw]) (by simp [Z,hv.start]) t).1

omit [FiniteDimensional ℝ X] in
theorem derivative_symmetric (hu : Work F U) (hf : ContDiff ℝ 1 F)
    (hd : fderiv ℝ F 0 = A) : A.toLinearMap.IsSymmetric := by
  intro y x
  change ⟪A y,x⟫_ℝ = ⟪y,A x⟫_ℝ
  rw [← hd,Census.symmetric hu hf,real_inner_comm]

/-- A non-refocusing linear response has an explicit nonzero scalar derivative. -/
theorem first_value (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) (hu : Work F U)
    (hx : F 0 = 0) (hd : fderiv ℝ F 0 = A)
    (mw : Motion A w u) (hw : w 0 = 0) (h : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪u 0,(hc.atTime h (0,s • w h)).1⟫_ℝ) (‖w h‖^2) 0 := by
  have hf : ContDiff ℝ 1 F := ha.contDiff
  have he := (innerSL ℝ (u 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (derivative_arrive hc hf h 0 0 (w h) 0)
  obtain ⟨q,v,hq,hv,mq⟩ := linear_response A (w h)
  have hy := divided_linear hc ha hx mq hq hd h
  rw [divided_zero,hv] at hy
  have hp := impulse_dual (derivative_symmetric hu hf hd) mq hq mw hw h
  rw [hv,real_inner_self_eq_norm_sq] at hp
  simpa [Function.comp_def,arrive,hy,real_inner_comm,hp,innerSL_apply_apply] using he

assert_kernel_only divided_linear
assert_kernel_only derivative_symmetric
assert_kernel_only first_value

end TetraStereo.Engine.RingSaddle.Passage
end
