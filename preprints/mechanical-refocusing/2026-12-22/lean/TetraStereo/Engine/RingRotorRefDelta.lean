import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReach
import TetraStereo.Engine.RingRotorRefAnalyticNetwork
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Full phase jets control the vertical response to a force discrepancy

Agreement through order n includes order zero. Differentiation takes away
one order, but the Newton field vanishes at a stationary launch. Applying
the derivative difference to this field restores the lost order.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Asymptotics
open scoped Topology ContDiff

section Estimates

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : E → Y} {n : ℕ}

/-- Currying the final slot drops one order of agreement. -/
theorem jet_fderiv_eq (hj : ∀ i ≤ n + 1, iteratedFDeriv ℝ i f 0 = iteratedFDeriv ℝ i g 0) :
    ∀ i ≤ n, iteratedFDeriv ℝ i (fderiv ℝ f) 0 = iteratedFDeriv ℝ i (fderiv ℝ g) 0 := by
  intro i hi
  have h := hj (i + 1) (Nat.succ_le_succ hi)
  rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply,Function.comp_apply] at h
  exact (continuousMultilinearCurryRightEquiv' ℝ i E Y).symm.injective h

/-- Peano estimate in the ambient norm, proved by applying the mean value
estimate at each derivative order. The target may itself be an operator space. -/
theorem jet_sub_isLittleO (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hj : ∀ i ≤ n, iteratedFDeriv ℝ i f 0 = iteratedFDeriv ℝ i g 0) :
    (fun z => f z - g z) =o[𝓝 0] fun z => ‖z‖ ^ n := by
  have eq : f 0 = g 0 := by
    simpa only [iteratedFDeriv_zero_apply] using
      congrArg (fun B : E [×0]→L[ℝ] Y => B 0) (hj 0 (Nat.zero_le _))
  induction n generalizing Y with
  | zero =>
    simp only [pow_zero,isLittleO_one_iff]
    simpa only [eq,sub_self] using
      (hf.continuous.tendsto 0).sub (hg.continuous.tendsto 0)
  | succ n ih =>
    obtain ⟨df,hf'⟩ := contDiff_infty_iff_fderiv.mp hf
    obtain ⟨dg,hg'⟩ := contDiff_infty_iff_fderiv.mp hg
    have hd := jet_fderiv_eq hj
    have eq' : fderiv ℝ f 0 = fderiv ℝ g 0 := by
      simpa only [iteratedFDeriv_zero_apply] using
        congrArg (fun B : E [×0]→L[ℝ] (E →L[ℝ] Y) => B 0) (hd 0 (Nat.zero_le _))
    have ho := ih hf' hg' hd eq'
    have h := convex_univ.isLittleO_pow_succ (f := fun z => f z - g z)
      (f' := fun z => fderiv ℝ f z - fderiv ℝ g z) (n := n) (mem_univ (0 : E))
      (fun z _ => ((df z).hasFDerivAt.sub (dg z).hasFDerivAt).hasFDerivWithinAt)
      (by simpa only [nhdsWithin_univ,sub_zero] using ho)
    simpa only [nhdsWithin_univ,eq,sub_self,sub_zero] using h

/-- Restrict a matching jet to any ray, with signed scaling on both sides of zero. -/
theorem jet_sub_ray (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hj : ∀ i ≤ n, iteratedFDeriv ℝ i f 0 = iteratedFDeriv ℝ i g 0) (z : E) :
    Tendsto (fun s : ℝ => (s ^ n)⁻¹ • (f (s • z) - g (s • z))) (𝓝[≠] 0) (𝓝 0) := by
  have hs : Tendsto (fun s : ℝ => s • z) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_id'.smul (continuous_const (y := z))).continuousWithinAt
      (x := (0 : ℝ)) (s := {0}ᶜ) |>.tendsto
  have ho := (jet_sub_isLittleO hf hg hj).comp_tendsto hs
  have hl : (fun s : ℝ => f (s • z) - g (s • z)) =o[𝓝[≠] 0] fun s => s ^ n := by
    apply IsLittleO.of_norm_right
    apply IsLittleO.of_const_mul_right (c := ‖z‖ ^ n)
    simpa only [Function.comp_def,norm_pow,norm_smul,mul_pow,mul_comm] using ho
  exact hl.tendsto_inv_smul_nhds_zero

/-- Acting on a vector field that vanishes at zero restores the order lost
by differentiating the sampled map. Only differentiability at zero is
needed for the vector field. -/
theorem jet_sub_field_ray (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hj : ∀ i ≤ n + 1, iteratedFDeriv ℝ i f 0 = iteratedFDeriv ℝ i g 0)
    {W : E → E} (hw : DifferentiableAt ℝ W 0) (hw₀ : W 0 = 0) (z : E) :
    Tendsto (fun s : ℝ => (s ^ (n + 1))⁻¹ •
      (fderiv ℝ f (s • z) - fderiv ℝ g (s • z)) (W (s • z))) (𝓝[≠] 0) (𝓝 0) := by
  have hr : HasDerivAt (fun s : ℝ => s • z) z 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const z
  have hw' : Tendsto (fun s : ℝ => s⁻¹ • W (s • z)) (𝓝[≠] 0) (𝓝 (fderiv ℝ W 0 z)) := by
    simpa only [Function.comp_apply,zero_add,zero_smul,hw₀,sub_zero] using
      (hw.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr (by simp)).tendsto_slope_zero
  have hD := jet_sub_ray (contDiff_infty_iff_fderiv.mp hf).2
    (contDiff_infty_iff_fderiv.mp hg).2 (jet_fderiv_eq hj) z
  have he : Continuous (fun u : (E →L[ℝ] Y) × E => u.1 u.2) :=
    isBoundedBilinearMap_apply.continuous
  simpa only [Function.comp_def,ContinuousLinearMap.smul_apply,map_smul,smul_smul,
    pow_succ,mul_inv_rev,ContinuousLinearMap.zero_apply] using
    (he.tendsto _).comp (hD.prodMk_nhds hw')

end Estimates

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {h : ℝ} {hc : Complete F} {hg : Complete G}

/-- The exact discrepancy identity uses the position component of the
intertwining relation for each flow. No vertical block is inverted. -/
theorem vertical_jet_identity (hc : Complete F) (hg : Complete G)
    (hf : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (h : ℝ) (z : X × X) :
    verticalBlock hc h z (F z.1 - G z.1) =
      (hc.atTime h z - hg.atTime h z).2 -
      ((fderiv ℝ (hc.atTime h) z - fderiv ℝ (hg.atTime h) z) (Flight.field G z)).1 := by
  have hc' : Differentiable ℝ (hc.atTime h) :=
    fun y => ((Census.linearization hc hf y).2 h).hasFDerivAt.differentiableAt
  have hg' : Differentiable ℝ (hg.atTime h) :=
    fun y => ((Census.linearization hg hG y).2 h).hasFDerivAt.differentiableAt
  change (fderiv ℝ (hc.atTime h) z (0,F z.1 - G z.1)).1 = _
  rw [show ((0,F z.1 - G z.1) : X × X) = (z.2,F z.1) - (z.2,G z.1) by simp,
    map_sub,(Census.generated hc hf h).intertwine hc',ContinuousLinearMap.sub_apply,
    Flight.field,(Census.generated hg hG h).intertwine hg']
  simp only [Prod.fst_sub,Prod.snd_sub]
  abel

/-- Equality of the full sampled phase jets at zero, including the values. -/
def SameJet (P Q : X × X → X × X) : Prop :=
  ∀ i ≤ 7, iteratedFDeriv ℝ i P 0 = iteratedFDeriv ℝ i Q 0

/-- Along each launch ray the full phase discrepancy is little-o of order seven. -/
theorem SameJet.phase (hj : SameJet (hc.atTime h) (hg.atTime h))
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ) (z : X × X) :
    Tendsto (fun s : ℝ => (s ^ 7)⁻¹ • (hc.atTime h (s • z) - hg.atTime h (s • z)))
      (𝓝[≠] 0) (𝓝 0) :=
  jet_sub_ray (hc.analytic_atTime hf h).contDiff (hg.analytic_atTime hG h).contDiff hj z

/-- The vertical response to the force discrepancy is also little-o of order
seven. This orientation only requires stationarity of the second force. -/
theorem SameJet.vertical (hj : SameJet (hc.atTime h) (hg.atTime h))
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ) (hg₀ : G 0 = 0) (x p : X) :
    Tendsto (fun s : ℝ => (s ^ 7)⁻¹ •
      verticalBlock hc h (s • x,s • p) (F (s • x) - G (s • x))) (𝓝[≠] 0) (𝓝 0) := by
  have hw : DifferentiableAt ℝ (Flight.field G) 0 := by
    have hd : ContDiff ℝ 1 G := hG.contDiff
    exact (show ContDiff ℝ 1 (Flight.field G) by unfold Flight.field; fun_prop).differentiable
      one_ne_zero 0
  have ht := jet_sub_field_ray (n := 6) (hc.analytic_atTime hf h).contDiff
    (hg.analytic_atTime hG h).contDiff hj hw (by simp [Flight.field,hg₀]) (x,p)
  have hl := (hj.phase hf hG (x,p)).snd_nhds.sub ht.fst_nhds
  rw [show ((0 : X × X).2 - (0 : X × X).1) = 0 by simp] at hl
  apply hl.congr'
  refine Eventually.of_forall fun s => ?_
  simpa only [Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,Prod.snd_sub,smul_sub] using
    (congrArg (fun y => (s ^ 7)⁻¹ • y)
      (vertical_jet_identity hc hg hf.contDiff hG.contDiff h (s • x,s • p))).symm

assert_kernel_only jet_fderiv_eq
assert_kernel_only jet_sub_isLittleO
assert_kernel_only jet_sub_ray
assert_kernel_only jet_sub_field_ray
assert_kernel_only vertical_jet_identity
assert_kernel_only SameJet
assert_kernel_only SameJet.phase
assert_kernel_only SameJet.vertical

end TetraStereo.Engine.RingSaddle.Passage
end
