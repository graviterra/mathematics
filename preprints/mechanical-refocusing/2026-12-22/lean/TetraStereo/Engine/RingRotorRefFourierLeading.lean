import TetraStereo.Engine.RingRotorRefFourierOscillator

/-!
# Leading homogeneous terms and their responses to moving inputs

The normalization here includes Taylor factorials. The increment lemma
uses strict differentiability only for the leading polynomial itself.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k n : ℕ} {F U : E → Y}

abbrev Scaled (n : ℕ) (f : ℝ → Y) (x : Y) : Prop :=
  Tendsto (fun s : ℝ => (s^n)⁻¹ • f s) (𝓝[≠] 0) (𝓝 x)

/-- Coefficient of degree n, including the possibility it is zero. -/
structure Leading (F : E → Y) (n : ℕ) (U : E → Y) : Prop where
  orig : AnalyticOnNhd ℝ F univ
  ana : AnalyticOnNhd ℝ U univ
  hom : ∀ (s : ℝ) x, U (s • x) = s^n • U x
  err : (fun x => F x - U x) =O[𝓝 0] fun x => ‖x‖ ^ (n+1)

theorem leading (ha : AnalyticOnNhd ℝ F univ)
    (ho : F =O[𝓝 0] fun z => ‖z‖ ^ n) : ∃ U, Leading F n U := by
  obtain ⟨p,hp⟩ := ha 0 (mem_univ _)
  refine ⟨fun z => p n (fun _ => z),ha,?_,?_,?_⟩
  · intro z _
    exact (p n).analyticAt.comp (show AnalyticAt ℝ (fun z : E => fun _ : Fin n => z) z
      from analyticAt_pi_iff.mpr fun _ => analyticAt_id)
  · intro s z
    simpa using (p n).map_smul_univ (fun _ => s) (fun _ => z)
  · have hs : p.partialSum (n + 1) = fun z => p n (fun _ => z) := by
      funext z
      refine Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n)) ?_
      intro j hj hji
      exact jet_diagonal_zero hp ho j ((Finset.mem_range_succ_iff.mp hj).lt_of_ne hji) z
    simpa only [zero_add, hs] using hp.isBigO_sub_partialSum_pow (n+1)

namespace Leading

theorem smooth (h : Leading F n U) : ContDiff ℝ ∞ U :=
  h.ana.contDiff

theorem jet (h : Leading F n U) (i : ℕ) (hi : i ≤ n) :
    iteratedFDeriv ℝ i F 0 = iteratedFDeriv ℝ i U 0 :=
  analytic_jet_eq_of_isBigO h.orig h.ana h.err i (Nat.lt_succ_of_le hi)

theorem ray (h : Leading F n U) (x : E) : Scaled n (fun s => F (s • x)) (U x) := by
  have e := jet_sub_ray h.orig.contDiff h.smooth h.jet x
  have z := e.add (tendsto_const_nhds (x := U x))
  rw [zero_add] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [smul_sub,h.hom,inv_smul_smul₀ (pow_ne_zero _ hs'),sub_add_cancel]

theorem dh (h : Leading F (n+1) U) {s : ℝ} (hs : s ≠ 0) (x : E) :
    fderiv ℝ U (s • x) = s ^ n • fderiv ℝ U x := by
  ext y
  have e : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have f := (h.smooth.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 e
    (by simp)
  have g := (h.smooth.differentiable (by simp) (s • x)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (e.const_smul s) (by simp)
  simp only [Function.comp_def,Pi.smul_apply,h.hom,map_smul] at g
  have r := g.unique (f.const_smul (s^(n+1)))
  rw [pow_succ',mul_smul] at r
  simpa only [inv_smul_smul₀ hs,ContinuousLinearMap.smul_apply] using congrArg (s⁻¹ • ·) r

theorem derivative (h : Leading F (n+1) U) (x : E) :
    Scaled n (fun s => fderiv ℝ F (s • x)) (fderiv ℝ U x) := by
  have e := jet_sub_ray (contDiff_infty_iff_fderiv.mp h.orig.contDiff).2
    (contDiff_infty_iff_fderiv.mp h.smooth).2 (jet_fderiv_eq h.jet) x
  have z := e.add (tendsto_const_nhds (x := fderiv ℝ U x))
  rw [zero_add] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [smul_sub,h.dh hs',inv_smul_smul₀ (pow_ne_zero _ hs'),sub_add_cancel]

end Leading

variable {x y : ℝ → E} {z d : E}

theorem scaled_bound (h : Scaled n x z) : x =O[𝓝[≠] 0] fun s => s ^ n := by
  have a := (isBigO_refl (fun s : ℝ => s ^ n) (𝓝[≠] (0:ℝ))).smul
    (h.isBigO_one (F := ℝ))
  simp only [smul_eq_mul,mul_one] at a
  refine a.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  exact smul_inv_smul₀ (pow_ne_zero _ hs') _

theorem scale_drop (h : Scaled (n+k) x z) (hk : 0 < k) : Scaled n x 0 := by
  have a : Tendsto (fun s : ℝ => s ^ k) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_pow hk.ne'] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s)
        (𝓝[≠] 0) (𝓝 0)).pow k)
  have b := a.smul h
  rw [zero_smul] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  simp only [pow_add,mul_inv_rev,mul_smul,smul_inv_smul₀ (pow_ne_zero _ hs')]

theorem scaled_apply {f : ℝ → E →L[ℝ] Y} {A : E →L[ℝ] Y}
    (hf : Scaled n f A) (hx : Scaled k x z) :
    Scaled (n+k) (fun s => f s (x s)) (A z) := by
  have hc : Continuous (fun u : (E →L[ℝ] Y) × E => u.1 u.2) :=
    continuous_fst.clm_apply continuous_snd
  apply (hc.continuousAt.tendsto.comp (hf.prodMk_nhds hx)).congr
  intro s
  simp only [Function.comp_apply,ContinuousLinearMap.smul_apply,map_smul,smul_smul,pow_add,mul_inv,mul_comm]

/-- An increment of order k+1 about a moving base of order one tests the
derivative of the leading polynomial at the limiting normalized base. -/
theorem Leading.increment (h : Leading F (n+1) U) (hx : Scaled 1 x z) (hy : Scaled 1 y z)
    (hd : Scaled (k+1) (fun s => x s - y s) d) :
    Scaled (n+(k+1)) (fun s => F (x s) - F (y s)) (fderiv ℝ U z d) := by
  have tx : x =O[𝓝[≠] 0] fun s => s := by simpa using scaled_bound hx
  have ty : y =O[𝓝[≠] 0] fun s => s := by simpa using scaled_bound hy
  have ts : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have a := uniform_comp ts ((h.orig 0 (mem_univ _)).sub (h.ana 0 (mem_univ _)))
    h.err tx ty (scaled_bound hd)
  have t : (fun s : ℝ => s^(n+1+(k+1))) =o[𝓝[≠] 0] fun s => s^(n+(k+1)) := by
    apply IsLittleO.of_norm_right
    apply IsLittleO.of_norm_left
    simp only [norm_pow]
    exact (isLittleO_norm_pow_norm_pow (by omega : n+(k+1) < n+1+(k+1))).mono
      nhdsWithin_le_nhds
  have b := (a.trans_isLittleO t).tendsto_inv_smul_nhds_zero
  let X := fun s : ℝ => s⁻¹ • x s
  let Y := fun s : ℝ => s⁻¹ • y s
  have px : Tendsto X (𝓝[≠] 0) (𝓝 z) := by simpa [X,Scaled] using hx
  have py : Tendsto Y (𝓝[≠] 0) (𝓝 z) := by simpa [Y,Scaled] using hy
  have pd : Scaled k (fun s => X s - Y s) d := by
    simpa only [Scaled,X,Y,← smul_sub,smul_smul,pow_succ,mul_inv] using hd
  have c := (h.smooth.hasStrictFDerivAt (x := z) (by simp)).isLittleO.comp_tendsto (px.prodMk_nhds py)
  have e := (c.trans_isBigO (scaled_bound pd)).tendsto_inv_smul_nhds_zero
  have w := (b.add e).add ((fderiv ℝ U z).continuous.continuousAt.tendsto.comp pd)
  rw [zero_add,zero_add] at w
  apply w.congr
  intro s
  simp only [Function.comp_apply,Pi.sub_apply,map_sub,map_smul,smul_sub, X, Y,h.hom,
    pow_add,mul_inv,inv_pow,smul_smul]
  module

assert_kernel_only leading
assert_kernel_only Leading.derivative
assert_kernel_only Leading.increment
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
