import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityFlow

/-! # A complete analytic auxiliary force realizing arbitrary lower moment vectors -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {j k : ℕ} {x z : X} {M : Fin n → ι → ℝ}

def term (J : ι → X →L[ℝ] Y) (j : ℕ) (c : ι → ℝ) (x : X) :=
  ∑ i, (coeff j * c i * (‖J i x‖^2)^(j+1)) • (J i).adjoint (J i x)

def clip (n : ℕ) (x : X) := (1 + (‖x‖^2)^(n+1))⁻¹

def aux (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (n : ℕ) (M : Fin n → ι → ℝ) (x : X) :=
  P x + clip n x • ∑ j, term J j.val (M j) x

def data (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (n : ℕ) (j : Fin n) (i : ι) :=
  mom I e i j.val

theorem term_smul (J : ι → X →L[ℝ] Y) (j : ℕ) (c : ι → ℝ) (s : ℝ) (x : X) :
    term J j c (s • x) = s^(2*(j+1)+1) • term J j c x := by
  simp only [term,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ s (2*(j+1)), pow_mul]
  congr 1
  ring

omit [FiniteDimensional ℝ X] in
theorem clip_smooth (n : ℕ) : ContDiff ℝ ω (clip n : X → ℝ) :=
  (contDiff_const.add ((contDiff_id.norm_sq ℝ).pow _)).inv (by intro x; positivity)

theorem term_smooth (J : ι → X →L[ℝ] Y) (j : ℕ) :
    ContDiff ℝ ω (Function.uncurry (term J j)) := by
  unfold Function.uncurry term
  apply ContDiff.sum
  intro i _
  have a : ContDiff ℝ ω (fun z : (ι → ℝ) × X => z.1 i) :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have b := (J i).contDiff.comp (show ContDiff ℝ ω (Prod.snd : (ι → ℝ) × X → X) from contDiff_snd)
  exact ((contDiff_const.mul a).mul ((b.norm_sq ℝ).pow _)).smul
    ((J i).adjoint.contDiff.comp b)

theorem aux_smooth (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (n : ℕ) :
    ContDiff ℝ ω (Function.uncurry (aux P J n)) := by
  unfold Function.uncurry aux
  refine (P.contDiff.comp contDiff_snd).add (((clip_smooth _).comp contDiff_snd).smul ?_)
  apply ContDiff.sum
  intro i _
  have a : ContDiff ℝ ω (fun z : (Fin n → ι → ℝ) × X => z.1 i) :=
    (ContinuousLinearMap.proj i : (Fin n → ι → ℝ) →L[ℝ] (ι → ℝ)).contDiff.comp contDiff_fst
  exact (term_smooth J i.val).comp (a.prodMk contDiff_snd)

assert_kernel_only term_smul
assert_kernel_only clip_smooth
assert_kernel_only term_smooth
assert_kernel_only aux_smooth
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
