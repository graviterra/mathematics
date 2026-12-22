import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageWronskian
import TetraStereo.Engine.RingRotorRefModalFourth

/-! # Linear rest trajectories and their terminal velocities -/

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

namespace Average
open MvPolynomial Radial
variable {κ : Type} {p : MvPolynomial κ ℝ} {C : κ → ℝ → ℝ}
variable {F : X → X} {A : X →L[ℝ] X} {D : ℝ → X → X} {m : ℕ}
    {y v q b : ℝ → X} {x : X} {hc : Complete F}
variable [Fintype κ] {w : κ → ℝ} {z : κ → X} {S : κ → ℝ → ℝ}

theorem linear_rest (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (f₀ : F 0 = 0) (ha : fderiv ℝ F 0 = A)
    (rest : ∀ x, (hc.flow (x,0) h).2 = 0)
    (lin : Motion A y v) (hy : y 0 = x) (hv : v 0 = 0) :
    v h = 0 ∧ ∀ t, ray hc x 0 t = y t := by
  have hf : ContDiff ℝ 1 F := af.contDiff
  have hl := (Census.linearization hc hf (0,0)).1
  let Z := fun t => Census.jacobian hc (0,0) t (x,0)
  have hz : Motion A (fun t => (Z t).1) (fun t => (Z t).2) := by
    refine ⟨hl.velocity hf _,fun a => ?_⟩
    have he := hl.acceleration hf (x,0) a
    rw [show hc.flow (0,0) a = (0,0) from still hc hf f₀ a] at he
    exact ha ▸ he
  have eq := hz.unique A.contDiff lin (by simp [Z,hl.start,hy]) (by simp [Z,hl.start,hv])
  have d (t : ℝ) := (hc.analytic_atTime af t (0,0) (mem_univ _)).differentiableAt.hasFDerivAt
  constructor
  · have a : HasDerivAt (fun s : ℝ => (s • x,(0:X))) (x,0) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const x).prodMk (hasDerivAt_const 0 (0:X))
    have dh : HasFDerivAt (hc.atTime h) (fderiv ℝ (hc.atTime h) (0,0)) ((0:ℝ) • x,0) := by
      simpa using d h
    have b := dh.snd.comp_hasDerivAt (0:ℝ) a
    have b' : HasDerivAt (fun s : ℝ => (hc.flow (s • x,0) h).2) (Z h).2 0 := b
    simp only [rest] at b'
    exact (eq h).2.symm.trans (b'.unique (hasDerivAt_const 0 (0:X)))
  intro t
  rw [ray_zero]
  exact (DFunLike.congr_fun (d t).fst.fderiv (x,0)).trans (eq t).1

def mix (z : κ → X) (a : κ → ℝ) := ∑ i, a i • z i

omit [FiniteDimensional ℝ X] in
theorem mode_motion (mode : ∀ i, A (z i) = w i • z i) (waves : Waves w S C)
    (a : κ → ℝ) :
    Motion A (fun t => mix z (fun i => C i t * a i))
      (fun t => ∑ i, (w i * S i t * a i) • z i) := by
  constructor
  · intro t
    apply HasDerivAt.fun_sum
    exact fun i _ => (((waves.flow i).velocity t).mul_const (a i)).smul_const (z i)
  intro t
  simp only [mix,map_sum,map_smul,mode,smul_smul]
  apply HasDerivAt.fun_sum
  intro i _
  convert ((((waves.flow i).position t).const_mul (w i)).mul_const (a i)).smul_const (z i)
    using 1
  ring_nf

assert_kernel_only linear_rest
assert_kernel_only mode_motion
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
