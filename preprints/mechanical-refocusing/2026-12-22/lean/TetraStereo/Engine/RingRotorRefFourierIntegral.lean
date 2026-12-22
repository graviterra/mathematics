import TetraStereo.Engine.RingRotorRefFourierBracket

/-!
# Duhamel formula for the full cubic coefficient
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {P : X →L[ℝ] X} {C : X × X → X × X} {N : ℝ → X → X}
  {h : ℝ}

theorem switch_deriv (hc : Complete F) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (y : X × X) (h t : ℝ) :
    HasDerivAt (fun u => hc.atTime (h-u) (hg.atTime u y))
      (fderiv ℝ (hc.atTime (h-t)) (hg.atTime t y)
        (0,G ((hg.atTime t y).1) - F ((hg.atTime t y).1))) t := by
  let M := fun p : ℝ × X × X => hc.atTime (h-p.1) p.2
  let a := hg.atTime t y
  have dm : Differentiable ℝ M :=
    ((show ContDiff ℝ 1 (fun p : ℝ × X × X => hc.flow p.2 p.1) from
      (hc.analytic_flow af).contDiff).comp
        (show ContDiff ℝ 1 (fun p : ℝ × X × X => (h-p.1,p.2)) by fun_prop)).differentiable
          one_ne_zero
  have e : (fun u => M (u,hc.flow a (u-t))) = fun _ => hc.atTime (h-t) a := by
    funext u
    change (hc.atTime (h-u) (hc.atTime (u-t) a)) = _
    rw [← hc.at_add af.contDiff,show u-t+(h-u) = h-t by ring]
  have r : HasDerivAt (fun u => hc.flow a (u-t)) (Flight.field F a) t := by
    simpa only [sub_self,hc.start,one_smul,Function.comp_def] using
      ((hc.solves a (t-t)).scomp (h := fun u => u-t) t ((hasDerivAt_id' t).sub_const t))
  have b := (dm _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk r)
  simp only [Function.comp_def,sub_self,hc.start] at b
  rw [e] at b
  have bz := b.unique (hasDerivAt_const t _)
  have d := (dm (t,a)).hasFDerivAt.comp a
    ((hasFDerivAt_const (𝕜 := ℝ) t a).prodMk (hasFDerivAt_id a))
  have d' : fderiv ℝ (hc.atTime (h-t)) a =
      (fderiv ℝ M (t,a)).comp (ContinuousLinearMap.inr ℝ ℝ (X × X)) := by
    exact d.fderiv
  have v := (dm _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hg.solves y t))
  convert v using 1
  change fderiv ℝ (hc.atTime (h-t)) a (0,G a.1-F a.1) = fderiv ℝ M (t,a) (1,Flight.field G a)
  rw [d']
  change fderiv ℝ M (t,a) (0,0,G a.1-F a.1) = _
  rw [show ((0:ℝ),(0:X),G a.1-F a.1) = ((1:ℝ),Flight.field G a) - (1,Flight.field F a) by
    simp [Flight.field,Prod.mk_sub_mk],map_sub,bz,sub_zero]


def U (hc : Complete F) (t : ℝ) := fderiv ℝ (hc.atTime t) 0

theorem U_cont (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) :
    Continuous (U hc) :=
  (Radial.smooth_jac hc af).continuous.comp (continuous_id'.prodMk continuous_const)

theorem U_motion (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (h0 : F 0 = 0) (hl : fderiv ℝ F 0 = P) (z : X × X) :
    Motion P (fun t => (U hc t z).1) (fun t => (U hc t z).2) := by
  have hf : ContDiff ℝ 1 F := af.contDiff
  have hv := (Census.linearization hc hf (0,0)).1
  refine ⟨hv.velocity hf _,fun u => ?_⟩
  have he := hv.acceleration hf z u
  rw [show hc.flow (0,0) u = (0,0) from still hc hf h0 u] at he
  rw [← hl]
  exact he

omit [FiniteDimensional ℝ X] in
theorem U_start (hc : Complete F) (z : X × X) : U hc 0 z = z := by
  simp [U,hc.at_zero]

theorem U_linear (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (h0 : F 0 = 0) (hl : fderiv ℝ F 0 = P) (hg : Complete P)
    (t : ℝ) (z : X × X) : hg.atTime t z = U hc t z := by
  have he := hg.actual P.contDiff (U_motion hc af h0 hl z) t
  rw [U_start] at he
  exact he

theorem cubic_integral (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (h0 : F 0 = 0) (hl : fderiv ℝ F 0 = P) (hg : Complete P)
    (hn : ContDiff ℝ 1 (Function.uncurry N))
    (he : ∀ (s : ℝ) x, F (s • x) = s • P x + s^3 • N s x)
    (c : Leading (fun z => hc.atTime h z - hg.atTime h z) 3 C) (z : X × X) :
    C z = ∫ t in (0:ℝ)..h, U hc (h-t) (0,N 0 (U hc t z).1) := by
  let K := fun s t => fderiv ℝ (hc.atTime (h-t)) (s • U hc t z) (0,N s (U hc t z).1)
  have cu := (U_cont hc af).clm_apply (continuous_const (y := z))
  have ck : Continuous (Function.uncurry K) := by
    have a : Continuous (fun p : ℝ × ℝ => U hc p.2 z) := cu.comp continuous_snd
    exact ((Radial.smooth_jac hc af).continuous.comp
      ((continuous_const.sub continuous_snd).prodMk (continuous_fst.smul a))).clm_apply
        (continuous_const.prodMk (hn.continuous.comp (continuous_fst.prodMk a.fst)))
  have ct : Continuous (fun s => ∫ t in (0:ℝ)..h, K s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := K) ck 0 h
  have e (s t : ℝ) : HasDerivAt
      (fun u => hc.atTime (h-u) (hg.atTime u (s • z))) ((-s^3) • K s t) t := by
    have a := switch_deriv hc hg af (s • z) h t
    rw [U_linear hc af h0 hl hg t,map_smul] at a
    rw [show (s • U hc t z).1 = s • (U hc t z).1 from rfl,he,map_smul,
      sub_add_cancel_left] at a
    unfold K
    rw [← map_smul, Prod.smul_mk (-s^3),smul_zero,neg_smul]
    exact a
  have b := (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  simp only [K,zero_smul] at b
  refine tendsto_nhds_unique (c.ray z) (b.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  have k : Continuous (K s) := ck.comp (continuous_const.prodMk continuous_id')
  have g := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e s t)
    ((continuous_const.smul k).intervalIntegrable (0:ℝ) h)
  rw [intervalIntegral.integral_smul,sub_self,hc.at_zero,hg.at_zero,id_eq,id_eq,sub_zero,
    neg_smul,← neg_sub (hc.atTime h (s • z)),neg_inj] at g
  rw [← g,inv_smul_smul₀ (pow_ne_zero _ hs')]

assert_kernel_only cubic_integral
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
