import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateCoefficient

/-! # Commuting the two scalar Taylor extractions -/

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

variable {f : ℝ × ℝ → ℝ}

def first (n : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  iteratedDeriv n (fun x => f (x,p.2)) p.1

def second (n : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  iteratedDeriv n (fun y => f (p.1,y)) p.2

theorem smooth_second (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (second n f) :=
  partials (f := fun x y => f (x,y)) hf n

theorem smooth_first (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (first n f) :=
  (smooth_second (hf.comp (contDiff_snd.prodMk contDiff_fst)) n).comp
    (contDiff_snd.prodMk contDiff_fst)

theorem swap_one (hf : ContDiff ℝ ∞ f) : first 1 (second 1 f) = second 1 (first 1 f) := by
  funext p
  obtain ⟨r,t⟩ := p
  have hd := hf.differentiable (by simp)
  have h₂ := (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)
  have a (x y : ℝ) : first 1 f (x,y) = fderiv ℝ f (x,y) (1,0) := by
    rw [first,iteratedDeriv_one]
    exact ((hd _).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))).deriv
  have b (x y : ℝ) : second 1 f (x,y) = fderiv ℝ f (x,y) (0,1) := by
    rw [second,iteratedDeriv_one]
    exact ((hd _).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))).deriv
  have dx := (((h₂ _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))).clm_apply
        (hasDerivAt_const r (0,1))).deriv
  have dy := (((h₂ _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))).clm_apply
        (hasDerivAt_const t (1,0))).deriv
  simp only [map_zero,add_zero,Function.comp_apply] at dx dy
  rw [first,second]
  simp only [iteratedDeriv_one,a,b]
  rw [dx,dy]
  exact hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    (1,0) (0,1)

theorem first_succ (f : ℝ × ℝ → ℝ) (n : ℕ) : first (n+1) f = first 1 (first n f) := by
  funext p
  simp [first,iteratedDeriv_succ]

theorem second_succ (f : ℝ × ℝ → ℝ) (n : ℕ) : second (n+1) f = second 1 (second n f) := by
  funext p
  simp [second,iteratedDeriv_succ]

theorem first_zero (f : ℝ × ℝ → ℝ) : first 0 f = f := by
  funext p
  simp [first]

theorem second_zero (f : ℝ × ℝ → ℝ) : second 0 f = f := by
  funext p
  simp [second]

theorem swap_first (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    first 1 (second n f) = second n (first 1 f) := by
  induction n with
  | zero => rw [second_zero,second_zero]
  | succ n ih => rw [second_succ _ n,swap_one (smooth_second hf n),ih,second_succ _ n]

theorem swap (hf : ContDiff ℝ ∞ f) (n l : ℕ) :
    first n (second l f) = second l (first n f) := by
  induction n with
  | zero => rw [first_zero,first_zero]
  | succ n ih => rw [first_succ _ n,ih,swap_first (smooth_first hf n),first_succ _ n]

assert_kernel_only smooth_second
assert_kernel_only smooth_first
assert_kernel_only swap_one
assert_kernel_only first_succ
assert_kernel_only second_succ
assert_kernel_only swap_first
assert_kernel_only swap
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
