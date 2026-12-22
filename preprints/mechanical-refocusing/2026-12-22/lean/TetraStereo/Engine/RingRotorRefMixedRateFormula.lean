import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateKernel

/-! # The sparse mixed Taylor coefficient of the true mechanical flow -/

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

variable {κ : Type} {v : κ → X} {w : κ → ℝ} {d : κ → ι → ℝ}
    {y : ι → Y} {S C : κ → ℝ → ℝ} {F G : X → X} {j l : ℕ}
variable {R B m ε : ℝ} {p : ℕ}
open Transport

def report (a : Stability.System P J R) (v : κ → X) (S C : κ → ℝ → ℝ) (h : ℝ)
    (j : ℕ) (q : Test κ) :=
  reading v S C h (splitField a.nodes a.bonds a.base a.symm).complete j q

def bias (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (v : κ → X) (S C : κ → ℝ → ℝ)
    (h : ℝ) (j : ℕ) (q : Test κ) (M : Fin j → ι → ℝ) :=
  reading v S C h (Stability.complete P J j M) j q

theorem formula (ax : Axes J P v w d y) (wave : Waves w S C)
    (a : Stability.System P J R) (ht : 0 < h) (j : ℕ) (q : Test κ) :
    report a v S C h j q =
      (∑ i, matrix d S C h j q i * (a.atoms i).val (fun u => u^j)) +
        bias P J v S C h j q (a.lowerData j) := by
  obtain ⟨x,c,b⟩ := q
  have A := splitField a.nodes a.bonds a.base a.symm
  have af : AnalyticOnNhd ℝ (field a.nodes a.bonds a.base) univ :=
    mixed_analytic (Finset.univ.sigma a.nodes) (fun p => a.bonds p.1 p.2) a.base
  have ag : AnalyticOnNhd ℝ (aux P J j (a.lowerData j)) univ :=
    (fixed_parameter (aux_smooth P J j) _).analyticOnNhd
  have B := Stability.complete P J j (a.lowerData j)
  let V := impulse v S C h b
  let N := 2*(j+1)
  let f := fun s : ℝ => Stability.read A.complete h (v x+s • v c) (v b) V N
  let g := fun s : ℝ => Stability.read B h (v x+s • v c) (v b) V N
  have df : ContDiff ℝ (step x c) f :=
    (smooth_line af A.complete h (v x) (v c) (v b) V N).of_le (WithTop.coe_le_coe.mpr le_top)
  have dg : ContDiff ℝ (step x c) g :=
    (smooth_line ag B h (v x) (v c) (v b) V N).of_le (WithTop.coe_le_coe.mpr le_top)
  have eq : (fun s => f s - g s) = fun s =>
      ∫ t in (0:ℝ)..h, S b (h-t)^2 * ∑ i, amp j d b (fun i => mom a.nodes a.bonds i j) i *
        (Modal.trace C d x i t + s * Modal.trace C d c i t)^(2*(j+1)) :=
    funext (before_extraction ax wave a.valid a.symm a.fixed ht j x c b)
  apply sub_eq_iff_eq_add.mp
  change extract (step x c) f - extract (step x c) g = _
  rw [extract,extract,← sub_div,← iteratedDeriv_fun_sub df.contDiffAt dg.contDiffAt,eq]
  exact extracted wave d (fun i => mom a.nodes a.bonds i j) j x c b h

def residual (a b : Stability.System P J R) (v : κ → X) (S C : κ → ℝ → ℝ)
    (h : ℝ) (j : ℕ) (q : Test κ) :=
  bias P J v S C h j q (b.lowerData j) - bias P J v S C h j q (a.lowerData j)

theorem point (ax : Axes J P v w d y) (wave : Waves w S C)
    (a b : Stability.System P J R) (ht : 0 < h) (j : ℕ) (q : Test κ) :
    report b v S C h j q - report a v S C h j q =
      (∑ i, matrix d S C h j q i * gap (a.atoms i) (b.atoms i) j) +
        residual a b v S C h j q := by
  rw [formula ax wave a ht,formula ax wave b ht,add_sub_add_comm,← Finset.sum_sub_distrib]
  simp only [residual,gap,mul_sub]

assert_kernel_only formula
assert_kernel_only point
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
