import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalCommon

/-! # The first derivative, the reversed impulse and the transpose identity -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

theorem complete_linear (P : X →L[ℝ] X) : Complete P := by
  intro x u
  obtain ⟨f,hf,hg⟩ := variation (continuous_const (y := liftLinear P)) (x,u)
  exact ⟨fun t => (f t).1,fun t => (f t).2,congrArg Prod.fst hf,congrArg Prod.snd hf,
    fun t => (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (hg t),
    fun t => (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (hg t)⟩

theorem tangent (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0)
    (df : fderiv ℝ F 0 = P) (m : Motion P q p) (t : ℝ) :
    fderiv ℝ (hc.atTime t) (0,0) (q 0,p 0) = (q t,p t) := by
  have hf : ContDiff ℝ 1 F := af.contDiff
  have hv := (Census.linearization hc hf (0,0)).1
  let y := (q 0,p 0)
  let W := fun t => Census.jacobian hc (0,0) t y
  have hw : Motion P (fun t => (W t).1) (fun t => (W t).2) := by
    refine ⟨hv.velocity hf _,fun u => ?_⟩
    have he := hv.acceleration hf y u
    rw [show hc.flow (0,0) u = (0,0) from still hc hf f0 u] at he
    exact df ▸ he
  have h := hw.unique P.contDiff m (by simp [W,y,hv.start]) (by simp [W,y,hv.start]) t
  exact Prod.ext h.1 h.2

theorem projected (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (t : ℝ) (y v : X × X) :
    fderiv ℝ (posMap hc t) y v = (fderiv ℝ (hc.atTime t) y v).1 :=
  DFunLike.congr_fun (hc.analytic_atTime af t y (mem_univ _)).differentiableAt.hasFDerivAt.fst.fderiv v

theorem dual (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (hw : Work F U)
    (t : ℝ) (y : X × X) (x d : X) :
    ⟪x,fderiv ℝ (posMap hc t) (rev (hc.atTime t y)) (0,d)⟫_ℝ =
    ⟪fderiv ℝ (posMap hc t) y (0,x),d⟫_ℝ := by
  rw [projected hc af,projected hc af]
  have h := (Census.symplectic hc af.contDiff hw t).form
    (rev (hc.atTime t y)) (rev (Census.jacobian hc y t (0,x))) (0,d)
  unfold Census.jacobian at h
  have e := Census.reversed_variation hc af.contDiff y (0,x) t
  unfold Census.jacobian at e
  rw [e] at h
  simpa only [Endpoint.omega,rev,inner_zero_left,inner_neg_right,sub_zero,zero_sub,
    neg_zero,neg_neg,real_inner_comm x] using h

theorem velocity (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (h : ℝ) (x : X) :
    fderiv ℝ (posMap hc h) (x,0) (0,F x) = (hc.atTime h (x,0)).2 := by
  rw [projected hc af]
  exact congrArg Prod.fst ((Census.generated hc af.contDiff h).intertwine
    (fun y => (hc.analytic_atTime af h y (mem_univ _)).differentiableAt) (x,0))

omit [FiniteDimensional ℝ X] in
theorem Strip.base {Q R : X × X → X} (hj : Strip n Q R) :
    fderiv ℝ Q (0,0) = fderiv ℝ R (0,0) :=
  congrArg (fun B : X [×0]→L[ℝ] (X × X →L[ℝ] X) => B 0) (hj 0 (Nat.zero_le _))

theorem initial_killed (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (wf : Work F U) (wg : Work G V) (f0 : F 0 = 0) (g0 : G 0 = 0)
    (hj : Strip n (posMap hc h) (posMap hg h)) (x : X) :
    fderiv ℝ (posMap hc h) (0,0) (0,fderiv ℝ F 0 x - fderiv ℝ G 0 x) = 0 := by
  let d := fderiv ℝ F 0 x - fderiv ℝ G 0 x
  have a := jetOmega_flow hc af wf h (0,0) (x,0) (0,d)
  have b := jetOmega_flow hg ag wg h (0,0) (x,0) (0,d)
  have eq := a.trans b.symm
  change jetOmega (fderiv ℝ (posMap hc h) (0,0)) _ _ _ _ _ _ =
    jetOmega (fderiv ℝ (posMap hg h) (0,0)) _ _ _ _ _ _ at eq
  rw [← hj.base] at eq
  simp only [jetOmega,jetN,Flight.field,f0,g0,show ((0:X),(0:X)) = 0 by rfl,
    map_zero,zero_add,sub_right_inj] at eq
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪fderiv ℝ (posMap hc h) (0,0) (0,d),fderiv ℝ (posMap hc h) (0,0)
    (0,fderiv ℝ F 0 x - fderiv ℝ G 0 x)⟫_ℝ = 0
  rw [show ((0:X),fderiv ℝ F 0 x - fderiv ℝ G 0 x) =
    ((0:X),fderiv ℝ F 0 x) - (0,fderiv ℝ G 0 x) by simp,
    map_sub,inner_sub_right]
  apply sub_eq_zero.mpr
  simpa only [d,show ((0:X),fderiv ℝ F 0 x - fderiv ℝ G 0 x) =
    ((0:X),fderiv ℝ F 0 x) - (0,fderiv ℝ G 0 x) by simp,map_sub] using eq

omit [FiniteDimensional ℝ X] in
theorem shift (m : Motion P q p) : Motion P p (fun t => P (q t)) :=
  ⟨m.velocity,fun t => P.hasFDerivAt.comp_hasDerivAt t (m.position t)⟩

theorem impulse (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0)
    (df : fderiv ℝ F 0 = P) (m : Motion P q p) (q0 : q 0 = 0) (p0 : p 0 = x) (h : ℝ) :
    fderiv ℝ (posMap hc h) (0,0) (0,x) = q h := by
  rw [projected hc af]
  simpa only [q0,p0] using congrArg Prod.fst (tangent hc af f0 df m h)

assert_kernel_only complete_linear
assert_kernel_only tangent
assert_kernel_only projected
assert_kernel_only dual
assert_kernel_only velocity
assert_kernel_only initial_killed
assert_kernel_only impulse
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
