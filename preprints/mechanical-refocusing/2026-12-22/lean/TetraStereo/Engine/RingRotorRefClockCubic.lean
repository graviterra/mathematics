import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockHarmonic

/-!
# Exact cubic balances for a resting launch

Pair the nonlinear motion with a scalar solution on any eigenaxis.
The resulting integral is continuous down to zero amplitude, where
homogeneity yields the cubic coefficient.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology
open Endpoint Refocus

namespace Clock

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P J : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {N : ℝ → X → X}
  {L M K : Set ℝ} {h t s k : ℝ} {x y z d : X}

open Radial MeasureTheory
variable {w j ρ : ℝ} {f g : ℝ → ℝ} {e : X}

theorem homogeneous (c : Cubic F P A T N) (u : ℝ) (x : X) :
    N 0 (u • x) = u^3 • N 0 x := by
  have a : Continuous (fun s => N s (u • x)) :=
    c.regular.comp (continuous_id'.prodMk continuous_const)
  have b : Continuous (fun s : ℝ => u^3 • N (s*u) x) :=
    continuous_const.smul (c.regular.comp ((continuous_id'.mul continuous_const).prodMk continuous_const))
  have eq (s : ℝ) (hs : s ≠ 0) : N s (u • x) = u^3 • N (s*u) x := by
    have e := c.expands s (u • x)
    rw [smul_smul,c.expands,map_smul,smul_smul,sub_right_inj,mul_pow,mul_smul] at e
    exact (smul_right_injective X (pow_ne_zero 3 hs) e).symm
  have r := tendsto_nhds_unique (a.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    ((b.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun s h => (eq s h).symm))
  simpa only [zero_mul] using r

variable [FiniteDimensional ℝ X]

def response (hc : Complete F) (N : ℝ → X → X) (z e : X) (f : ℝ → ℝ) (t ρ : ℝ) :=
  ∫ u in (0:ℝ)..t, f u * ⟪e,N ρ (ray hc z ρ u)⟫_ℝ

theorem response_cont (c : Cubic F P A T N) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hf : Continuous f) (z e : X) (t : ℝ) : Continuous (response hc N z e f t) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun ρ u => f u * ⟪e,N ρ (ray hc z ρ u)⟫_ℝ)
  exact (hf.comp continuous_snd).mul (continuous_const.inner
    (c.regular.comp (continuous_fst.prodMk (ray_cont hc af z))))

theorem response_zero (c : Cubic F P A T N) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (a : Wave w) (hz : P z = w • z) (e : X) (f : ℝ → ℝ) (t : ℝ) :
    response hc N z e f t 0 =
      (∫ u in (0:ℝ)..t, f u * a.C u ^ 3) * ⟪e,N 0 z⟫_ℝ := by
  have ef : fderiv ℝ F 0 z = w • z := by rw [c.derivative af.contDiff,hz]
  rw [response,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [eigen_rest hc af c.still ef a.motion a.S0 a.C0,homogeneous c,real_inner_smul_right,mul_assoc]

theorem balance (c : Cubic F P A T N) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F U) (h : Motion (fun y => j*y) f g) (ef : P e = j • e) (z : X) (t ρ : ℝ) :
    g t * ⟪e,(hc.atTime t (ρ • z,0)).1⟫_ℝ - f t * ⟪e,(hc.atTime t (ρ • z,0)).2⟫_ℝ =
      g 0 * (ρ * ⟪e,z⟫_ℝ) + ρ^3 * response hc N z e f t ρ := by
  let q := fun u => (hc.flow (ρ • z,0) u).1
  let v := fun u => (hc.flow (ρ • z,0) u).2
  have m : Motion F q v := hc.run (ρ • z,0)
  have hp := derivative_symmetric hw af.contDiff (c.derivative af.contDiff)
  let H := fun u => g u * ⟪e,q u⟫_ℝ - f u * ⟪e,v u⟫_ℝ
  have der (u : ℝ) : HasDerivAt H (ρ^3 * (f u * ⟪e,N ρ (ray hc z ρ u)⟫_ℝ)) u := by
    have pos : q u = ρ • ray hc z ρ u := ray_exact hc af c.still z ρ u
    have eq : ⟪e,F (q u)⟫_ℝ = j * ⟪e,q u⟫_ℝ - ρ^3 * ⟪e,N ρ (ray hc z ρ u)⟫_ℝ := by
      have e' : ⟪e,P (q u)⟫_ℝ = ⟪P e,q u⟫_ℝ := (hp e (q u)).symm
      rw [ef,real_inner_smul_left] at e'
      rw [← e',pos,c.expands,map_smul,inner_sub_right]
      simp only [real_inner_smul_right]
    convert ((h.velocity u).mul ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt u (m.position u))).sub
      ((h.position u).mul ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt u (m.velocity u))) using 1
    simp only [Function.comp_apply,innerSL_apply_apply,eq]
    ring
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun u => (h.position u).continuousAt
  have cr : Continuous (fun u => ray hc z ρ u) :=
    (ray_cont hc af z).comp (continuous_const.prodMk continuous_id')
  have ct : Continuous (fun u => ρ^3 * (f u * ⟪e,N ρ (ray hc z ρ u)⟫_ℝ)) :=
    continuous_const.mul (cf.mul (continuous_const.inner
      (c.regular.comp (continuous_const.prodMk cr))))
  rw [response,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u) (ct.intervalIntegrable _ _)]
  have eq : H 0 = g 0 * (ρ * ⟪e,z⟫_ℝ) := by simp [H,q,v,hc.start,real_inner_smul_right]
  rw [eq,add_sub_cancel]
  rfl

assert_kernel_only homogeneous
assert_kernel_only response
assert_kernel_only response_cont
assert_kernel_only response_zero
assert_kernel_only balance

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
