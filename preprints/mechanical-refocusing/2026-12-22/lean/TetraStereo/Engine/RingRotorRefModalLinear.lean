import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalDark

/-! # Five orders and one velocity input confine the linear discrepancy to silent modes -/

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

variable {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

theorem eigen_quiet (he : Valid J I e) (hh : H.toLinearMap.IsSymmetric)
    (g : Cubic G P A T N) (ag : AnalyticOnNhd ℝ G univ) (wg : Work G V)
    (hj : ∀ t ∈ L, One 4 (posMap (splitField I e H hh).complete |t|) (posMap hg |t|))
    {l : ℝ} (ne : l ≠ 0) (hx : near I e H x - P x = l • x) :
    x ∈ quiet (H + det I e) (det I e) L := by
  have a := splitField I e H hh
  have af := mixed_analytic (Finset.univ.sigma I) (fun i => e i.1 i.2) H
  have c := mixed_cubic (Finset.univ.sigma I) (fun i => e i.1 i.2) H
  obtain ⟨w,u,w0,u0,mw⟩ := linear_response (H + det I e) x
  obtain ⟨q,p,q0,p0,mq⟩ := linear_response (near I e H) x
  refine ⟨w,u,w0,u0,mw,?_⟩
  intro t ht
  obtain ⟨qh,small⟩ := paired_eigen c g af ag a.work wg (abs_nonneg t) (hj t ht) mq q0 p0 ne hx
  apply c.undetected mq q0 mw w0 (u0.trans p0.symm) (abs_nonneg t) qh
  by_cases nz : t = 0
  · intro s hs
    rw [nz,abs_zero,Icc_self,mem_singleton_iff] at hs
    rw [hs,q0,map_zero]
  have rem (s : ℝ) (y : X) :
      field I e H (s • y) - near I e H (s • y) = s^3 • tail I e 0 s y := by
    rw [layer_init,layer,map_smul,smul_add,add_sub_cancel_left,smul_smul,pow_succ' s 2]
  exact probe_dark he (abs_pos.mpr nz) mq q0
    (probe a af c.still (c.derivative a.regular) nz mq q0 p0 qh
      (D := tail I e 0) (layer_smooth I e H 1) rem small)

theorem difference_quiet (he : Valid J I e) (hh : H.toLinearMap.IsSymmetric)
    (g : Cubic G P A T N) (ag : AnalyticOnNhd ℝ G univ) (wg : Work G V)
    (hj : ∀ t ∈ L, One 4 (posMap (splitField I e H hh).complete |t|) (posMap hg |t|))
    (y : X) :
    near I e H y - P y ∈ quiet (H + det I e) (det I e) L := by
  let D := near I e H - P
  let W := quiet (H + det I e) (det I e) L
  have a := splitField I e H hh
  have c := mixed_cubic (Finset.univ.sigma I) (fun i => e i.1 i.2) H
  have sy : D.toLinearMap.IsSymmetric :=
    (derivative_symmetric a.work a.regular (c.derivative a.regular)).sub
      (derivative_symmetric wg ag.contDiff (g.derivative ag.contDiff))
  let B := sy.eigenvectorBasis (show Module.finrank ℝ X = Module.finrank ℝ X from rfl)
  have im (i : Fin (Module.finrank ℝ X)) : D (B i) ∈ W := by
    have hi : D (B i) = sy.eigenvalues rfl i • B i := sy.apply_eigenvectorBasis rfl i
    rw [hi]
    by_cases hz : sy.eigenvalues rfl i = 0
    · simp [hz]
    exact W.smul_mem _ (eigen_quiet he hh g ag wg hj hz hi)
  change D y ∈ W
  rw [← B.sum_repr' y,map_sum]
  exact W.sum_mem fun i _ => by rw [map_smul]; exact W.smul_mem _ (im i)

assert_kernel_only eigen_quiet
assert_kernel_only difference_quiet
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
