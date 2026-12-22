import TetraStereo.Engine.RingRotorRefFourierLeading

/-!
# The embedding identity at the scale_first observable degree
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff


variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {f g : ℝ → E} {x y : E}

theorem scale_ray (x : E) : Scaled 1 (fun s => s • x) x := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [pow_one,inv_smul_smul₀ (show s ≠ 0 from hs)]

theorem scale_map (L : E →L[ℝ] Y) (hf : Scaled n f x) :
    Scaled n (fun s => L (f s)) (L x) := by
  simpa only [Function.comp_def,map_smul,Scaled] using (L.continuous.tendsto x).comp hf

theorem scale_add (hf : Scaled n f x) (hg : Scaled n g y) :
    Scaled n (fun s => f s + g s) (x + y) := by
  simpa only [Scaled,smul_add] using hf.add hg

theorem scale_sub (hf : Scaled n f x) (hg : Scaled n g y) :
    Scaled n (fun s => f s - g s) (x - y) := by
  simpa only [Scaled,smul_sub] using hf.sub hg

variable {P Q X Y₁ C D B : E → E} {L S : E →L[ℝ] E} {z : E}

theorem scale_first (c : Leading (fun z => Q z - S z) 3 C) (hz : S z = z) :
    Scaled 1 (fun s => Q (s • z)) z := by
  have a := scale_drop (n := 1) (k := 2) (c.ray z) (by decide)
  have b := scale_add a (scale_ray z)
  simpa only [map_smul,hz,sub_add_cancel,zero_add] using b

theorem strict_increment (hx : ContDiff ℝ 1 X)
    (hl : fderiv ℝ X 0 = L) (hf : Scaled 1 f z) (hg : Scaled 1 g z)
    (hd : Scaled n (fun s => f s - g s) x) :
    Scaled n (fun s => X (f s) - X (g s)) (L x) := by
  have a : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Scaled,pow_zero,inv_one,one_smul] using scale_drop (n := 0) (k := 1) hf (by decide)
  have b : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Scaled,pow_zero,inv_one,one_smul] using scale_drop (n := 0) (k := 1) hg (by decide)
  have e := (hx.hasStrictFDerivAt (x := 0) one_ne_zero).isLittleO.comp_tendsto (a.prodMk_nhds b)
  rw [hl] at e
  have i := (e.trans_isBigO (scaled_bound hd)).tendsto_inv_smul_nhds_zero
  have j := i.add (scale_map L hd)
  simpa only [Function.comp_def,smul_sub,sub_add_cancel,zero_add,Scaled] using j

/-- Subtract the exact flow identities before passing to the leading
coefficient. This avoids assuming that the next force terms agree. -/
theorem response_identity
    (ap : AnalyticOnNhd ℝ P univ) (aq : AnalyticOnNhd ℝ Q univ)
    (hx : ContDiff ℝ 1 X) (h0 : X 0 = 0) (hl : fderiv ℝ X 0 = L)
    (px : ∀ z, fderiv ℝ P z (X z) = X (P z))
    (qy : ∀ z, fderiv ℝ Q z (Y₁ z) = Y₁ (Q z))
    (d : Leading (fun z => P z - Q z) (n+3) D)
    (c : Leading (fun z => Q z - S z) 3 C)
    (e : Leading (fun z => X z - Y₁ z) (n+1) B)
    (hz : S z = z) (hs : ∀ z, S (X z - Y₁ z) = X z - Y₁ z) :
    fderiv ℝ D z (L z) = L (D z) + fderiv ℝ B z (C z) - fderiv ℝ C z (B z) := by
  have tx : Scaled 1 (fun s => X (s • z)) (L z) := by
    have h : HasDerivAt (fun s : ℝ => s • z) z 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const z
    simpa only [Scaled,Function.comp_apply,zero_add,zero_smul,h0,sub_zero,hl,pow_one] using
      (((hx.differentiable one_ne_zero 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 h
        (by simp)).tendsto_slope_zero)
  have a := scaled_apply (d.derivative z) tx
  have tq := scale_first c hz
  have tp : Scaled 1 (fun s => P (s • z)) z := by
    have b := d.ray z
    rw [show n+3 = 1+(n+2) by omega] at b
    simpa only [sub_add_cancel,zero_add] using
      scale_add (scale_drop b (by omega)) tq
  have b := strict_increment hx hl tp tq (d.ray z)
  have f := e.increment tq (scale_ray z) (k := 2)
    (by simpa only [map_smul,hz] using c.ray z)
  have g := scaled_apply (c.derivative z) (e.ray z)
  rw [show 2 + (n+1) = n+3 by omega] at g
  have l := scale_sub (scale_add b f) g
  refine tendsto_nhds_unique a (l.congr ?_)
  intro s
  have dp := (ap (s • z) (mem_univ _)).differentiableAt
  have dq := (aq (s • z) (mem_univ _)).differentiableAt
  dsimp only
  rw [fderiv_fun_sub dp dq,fderiv_fun_sub dq S.differentiableAt,S.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.sub_apply,hs]
  simp only [map_sub,px,qy]
  module

assert_kernel_only response_identity

/-- Only two finite increments are needed to extract the next coefficient
of a reversible return. The result is a limit of the original discrepancy. -/
theorem reversal_identity
    {W : E →L[ℝ] E} (b : E →L[ℝ] Y)
    (p : ∀ x, P (W (P x)) = W x)
    (q : ∀ x, Q (W (Q x)) = W x)
    (d : Leading (fun z => P z - Q z) (n+3) D)
    (a : Leading (fun z => P z - S z) 3 C)
    (c : Leading (fun z => Q z - S z) 3 C)
    (hz : S z = z) (hw : W z = z)
    (hs : ∀ x, b (S (W (P x - Q x))) = b (P x - Q x)) :
    Scaled (n+5) (fun s => b (P (s • z) - Q (s • z)))
      ((-1/2:ℝ) • b (fderiv ℝ D z (W (C z)) + fderiv ℝ C z (W (D z)))) := by
  have tp := scale_map W (scale_first a hz)
  have tq := scale_map W (scale_first c hz)
  rw [hw] at tp tq
  have i := d.increment tq (scale_ray z) (k := 2)
    (by simpa only [map_sub,map_smul,hz,hw] using scale_map W (c.ray z))
  have j := a.increment tp tq (k := n+2)
    (by simpa only [map_sub] using scale_map W (d.ray z))
  rw [show 2+(n+2+1) = n+2+(2+1) by omega] at j
  have r := scale_map b (scale_add i j)
  apply (r.const_smul (-1/2:ℝ)).congr
  intro s
  have e := hs (s • z)
  simp only [map_sub] at e
  simp only [q,p,map_sub,map_add,show n+2+(2+1) = n+5 by omega]
  linear_combination (norm := module) (1/2:ℝ) • (s^(n+5))⁻¹ • e

assert_kernel_only reversal_identity
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
