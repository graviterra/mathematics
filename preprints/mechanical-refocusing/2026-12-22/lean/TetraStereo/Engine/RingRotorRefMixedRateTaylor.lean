import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateSwitch

/-! # Ordinary partial coefficients equal the two-mode measurements -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate

open Set Filter Asymptotics Endpoint Refocus Modal Stability
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

theorem interchange {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n l : ℕ) :
    extract l (fun s => extract n (fun t => f (t,s))) =
      extract n (fun t => extract l (fun s => f (t,s))) := by
  unfold extract
  rw [iteratedDeriv_div_const,iteratedDeriv_div_const,div_div,div_div,mul_comm]
  exact congrArg (· / ((l.factorial:ℝ)*n.factorial)) (congrFun (swap hf n l).symm (0,0))

theorem peel {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {l n : ℕ} (hl : l ≤ n) :
    extract n (fun t => t^l * f t) = extract (n-l) f := by
  have d : ContDiffAt ℝ n f 0 := (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [extract,extract,iteratedDeriv_fun_mul (by fun_prop) d,
    Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr (by omega))]
  · rw [iteratedDeriv_fun_pow_zero,if_pos rfl]
    have h : (n.choose l:ℝ) * l.factorial * (n-l).factorial = (n.factorial:ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
    rw [div_eq_div_iff (by positivity) (by positivity),← h]
    ring
  · intro i _ ne
    rw [iteratedDeriv_fun_pow_zero,if_neg ne,Nat.cast_zero,mul_zero,zero_mul]

theorem bivariate {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {n l : ℕ} (hl : l ≤ n) :
    extract l (fun s => extract n (fun t => f (t,t*s))) =
      extract (n-l) (fun t => extract l (fun u => f (t,u))) := by
  have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (p.1,p.1*p.2)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd))
  have he (t : ℝ) : extract l (fun s => f (t,t*s)) = t^l * extract l (fun s => f (t,s)) := by
    have h : ContDiff ℝ l (fun s => f (t,s)) :=
      (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [extract,extract,iteratedDeriv_comp_const_mul h t]
    simp only [mul_zero,mul_div_assoc]
  rw [interchange hg n l]
  simp_rw [he]
  exact peel (((smooth_second hf l).comp (contDiff_id.prodMk contDiff_const)).div_const _) hl

variable {F : X → X}

def surface (c : Complete F) (h : ℝ) (x y z : X) (V : X × X) (p : ℝ × ℝ) :=
  ⟪z,fderiv ℝ (posMap c h) (p.1 • x + p.2 • y,0) V⟫_ℝ

theorem ordinary (af : AnalyticOnNhd ℝ F univ) (c : Complete F)
    (h : ℝ) (x y z : X) (V : X × X) {n l : ℕ} (hl : l ≤ n) :
    mixed c h x y z V n l =
      extract (n-l) (fun t => extract l (fun u => surface c h x y z V (t,u))) := by
  have f : ContDiff ℝ ∞ (posMap c h) := (posMap_analytic _ af _).contDiff
  have d : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 • x + p.2 • y,(0:X))) := by fun_prop
  have df := (contDiff_infty_iff_fderiv.mp f).2
  have g : ContDiff ℝ ∞ (surface c h x y z V) :=
    (innerSL ℝ z).contDiff.comp ((df.comp d).clm_apply contDiff_const)
  rw [← bivariate g hl]
  unfold mixed extract Stability.read Stability.signal surface
  simp only [smul_add,smul_smul]

assert_kernel_only interchange
assert_kernel_only peel
assert_kernel_only bivariate
assert_kernel_only ordinary
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
