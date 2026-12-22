import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalFlow

/-! # An exact retuning on the silent space from measured first derivatives -/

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

theorem projection_law (a : Split F U A T) (c : Cubic F P A T N) (hl : h ∈ L) (hn : h ≠ 0)
    (D : X →L[ℝ] X) (hd : D.toLinearMap.IsSymmetric) (hs : ∀ x, D x ∈ quiet A T L)
    (x : X) :
    let π := (quiet A T L).starProjection
    π (F x + D x) = (P + D) (π x) := by
  intro π
  have dp : D (π x) = D x := by
    apply ext_inner_right ℝ
    intro z
    have a : ⟪D (π x),z⟫_ℝ = ⟪π x,D z⟫_ℝ := hd _ _
    have b : ⟪D x,z⟫_ℝ = ⟪x,D z⟫_ℝ := hd _ _
    rw [a,b,eq_comm,← sub_eq_zero,← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero x _ (hs z)
  have hp : π (F x) = A (π x) := a.project_force hl hn x
  have hx : π (D x) = D x := Submodule.starProjection_eq_self_iff.mpr (hs x)
  rw [map_add,hp,hx,ContinuousLinearMap.add_apply,dp,
    c.agrees _ (quiet_dark hl hn ((quiet A T L).starProjection_apply_mem x))]

theorem projected_linear {π : X →L[ℝ] X}
    (hg : Complete G) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0)
    (df : fderiv ℝ F 0 = P) (he : ∀ x, π (G x) = P (π x))
    (z : X × X) (t : ℝ) :
    π (posMap hg t z) = fderiv ℝ (posMap hc t) (0,0) (π z.1,π z.2) := by
  have a := hg.run z
  have b : Motion P (fun t => π (hg.flow z t).1) (fun t => π (hg.flow z t).2) := by
    refine ⟨fun t => π.hasFDerivAt.comp_hasDerivAt t (a.position t),fun t => ?_⟩
    rw [← he]
    exact π.hasFDerivAt.comp_hasDerivAt t (a.velocity t)
  rw [projected hc af]
  simpa only [hg.start] using congrArg Prod.fst (tangent hc af f0 df b t).symm

/-- Replace F by G = F + D. If D is silent for F and its target linear
flow has the same position derivative, the sampled positions are unchanged. -/
theorem retune (a : Split F U A T) (c : Cubic F P A T N) (af : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (D : X →L[ℝ] X) (hd : D.toLinearMap.IsSymmetric) (hs : ∀ x, D x ∈ quiet A T L)
    (hg : Complete G) (hg' : ∀ x, G x = F x + D x)
    {R : X → X} (hr : Complete R) (ar : AnalyticOnNhd ℝ R univ)
    (r0 : R 0 = 0) (dr : fderiv ℝ R 0 = P + D) (t : ℝ)
    (hj : fderiv ℝ (posMap a.complete t) (0,0) = fderiv ℝ (posMap hr t) (0,0)) :
    posMap a.complete t = posMap hg t := by
  let π := (quiet A T L).starProjection
  have e (x : X) : π (F x) = P (π x) := by
    rw [c.agrees _ (quiet_dark hl hn ((quiet A T L).starProjection_apply_mem x))]
    exact a.project_force hl hn x
  have e' (x : X) : π (G x) = (P+D) (π x) := by
    rw [hg']
    exact projection_law a c hl hn D hd hs x
  funext z
  have one := projected_linear a.complete a.complete af c.still (c.derivative a.regular) e z t
  have two := projected_linear hg hr ar r0 dr e' z t
  rw [hj] at one
  have ep := one.trans two.symm
  have diff (x : X) : F x-G x ∈ quiet A T L := by
    rw [hg',sub_add_cancel_left]
    exact (quiet A T L).neg_mem (hs x)
  have m : posMap a.complete t z - posMap hg t z ∈ quiet A T L :=
    (a.same_outside hl hn diff (a.complete.run z) (hg.run z)
      (by simp [a.complete.start,hg.start]) (by simp [a.complete.start,hg.start]) t).1
  apply sub_eq_zero.mp
  have ma : π (posMap a.complete t z - posMap hg t z) =
      posMap a.complete t z - posMap hg t z := Submodule.starProjection_eq_self_iff.mpr m
  rw [← ma,map_sub,ep,sub_self]

assert_kernel_only projection_law
assert_kernel_only projected_linear
assert_kernel_only retune
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
