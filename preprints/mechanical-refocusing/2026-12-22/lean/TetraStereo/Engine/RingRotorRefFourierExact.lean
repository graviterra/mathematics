import TetraStereo.Engine.RingRotorRefFourierFamily

/-!
# Exact derivatives at rest and with one velocity input
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {P : X →L[ℝ] X} {C : X × X → X × X} {N : ℝ → X → X}
  {h : ℝ}

open LinearFlow

variable {a d : X} {b : X →L[ℝ] ℝ}
  {B D : X × X → X × X} {α : ℝ} {j r : ℕ}

theorem Reading.distinguish {hc : Complete F} {hg : Complete G}
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (h : Reading (hc.atTime (2*π)) (hg.atTime (2*π)) a b (2*r) α) (hn : α ≠ 0) :
    let f := posMap hc (2*π)
    let g := posMap hg (2*π)
    (¬ AtRest (4*r+2) (fderiv ℝ f) (fderiv ℝ g)) ∧ ¬ AtRest (4*r+5) f g := by
  intro f g
  have l : ContDiff ℝ ∞ f := (posMap_analytic hc af _).contDiff
  have m : ContDiff ℝ ∞ g := (posMap_analytic hg ag _).contDiff
  constructor
  · intro e
    have hr := e.ray (contDiff_infty_iff_fderiv.mp l).2 (contDiff_infty_iff_fderiv.mp m).2 a
    let v := b.comp (ContinuousLinearMap.apply ℝ X ((0:X),a))
    have z := (v.continuous.tendsto 0).comp hr
    rw [map_zero] at z
    have k := h.1
    rw [show 2*(2*r)+2=4*r+2 by omega] at k
    apply entry_ne r hn
    refine tendsto_nhds_unique k (z.congr ?_)
    intro s
    let x := (s • a,(0:X))
    have u := (hc.analytic_atTime af (2*π) x (mem_univ _)).differentiableAt
    have w := (hg.analytic_atTime ag (2*π) x (mem_univ _)).differentiableAt
    have d : fderiv ℝ f x = (ContinuousLinearMap.fst ℝ X X).comp (fderiv ℝ (hc.atTime (2*π)) x) :=
      u.hasFDerivAt.fst.fderiv
    have p : fderiv ℝ g x = (ContinuousLinearMap.fst ℝ X X).comp (fderiv ℝ (hg.atTime (2*π)) x) :=
      w.hasFDerivAt.fst.fderiv
    change v (_ • (fderiv ℝ f x - fderiv ℝ g x)) = _
    dsimp only
    rw [d,p,fderiv_fun_sub u w,map_smul]
    rfl
  · intro e
    have hr := e.ray l m a
    have z := (b.continuous.tendsto 0).comp hr
    rw [map_zero] at z
    apply rest_ne (2*r) hn
    have k := h.2
    rw [show 2*(2*r)+5=4*r+5 by omega] at k
    refine tendsto_nhds_unique k (z.congr ?_)
    intro s
    simp only [Function.comp_apply,map_smul]
    rfl

assert_kernel_only Reading.distinguish

open Endpoint Refocus MassCycle MassCycle.Square Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {y : Y} {p q : RingData} {n : ℕ}


theorem exact_family (hy : ‖y‖ = 1) (g : Grids r) (hr : 1 ≤ r) :
    let f := posMap (spec (Y := Y) (first g)) (2*π)
    let h := posMap (spec (Y := Y) (second g)) (2*π)
    MatchAt (4*r+2) f h ∧
    (¬ AtRest (4*r+2) (fderiv ℝ f) (fderiv ℝ h)) ∧
    AtRest (4*r+4) f h ∧ ¬ AtRest (4*r+5) f h := by
  obtain ⟨h,_,_,e⟩ := family hy g hr
  have k := e.distinguish (analytic _) (analytic _) h
  refine ⟨?_,k.1,rest_jet g hr,k.2⟩
  intro i hi
  let l := ContinuousLinearMap.fst ℝ (Positions 4 Y) (Positions 4 Y)
  have c (w : RingData) : ContDiff ℝ ∞ ((spec (Y := Y) w).atTime (2*π)) :=
    ((spec w).analytic_atTime (analytic w) _).contDiff
  change iteratedFDeriv ℝ i (l ∘ (spec (first g)).atTime (2*π)) 0 =
      iteratedFDeriv ℝ i (l ∘ (spec (second g)).atTime (2*π)) 0
  rw [l.iteratedFDeriv_comp_left (c (first g)).contDiffAt (i := i) (by exact mod_cast le_top),
    l.iteratedFDeriv_comp_left (c (second g)).contDiffAt (i := i) (by exact mod_cast le_top),
    full_jet g hr i hi]

assert_kernel_only exact_family
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
