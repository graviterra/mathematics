import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusRegular
import TetraStereo.Engine.RingRotorCensusCap

/-!
# Single-time recovery from capped endpoint observations

At every time outside the common countable exceptional set, one
trajectory with strictly affordable endpoint velocities recovers the
force at both endpoints. On individual trajectories the smaller set of
conjugate times suffices. Interior speeds may be arbitrary.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter Endpoint
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {U V : X → ℝ} {F G : X → X} {L M : Set ℝ}
  {h B : ℝ} {z : X × X} {x : X}

theorem slow_near (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) :
    ∀ᶠ w in 𝓝 z, kinetic w.2 < B ∧ kinetic (hc.atTime h w).2 < B := by
  have hk : Continuous (fun w : X × X => kinetic w.2) := by unfold kinetic; fun_prop
  exact (hk.continuousAt.eventually (gt_mem_nhds h₁)).and
    ((hk.comp (hc.at_continuous hd h)).continuousAt.eventually (gt_mem_nhds h₂))

theorem regular_visible (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ conjugate (jacobian hc z))
    (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) :
    F z.1 = G z.1 := by
  apply force_of_gradient hu hv z.1
  apply flat_regular hc hd (hu.diff.sub hv.diff) hh
  filter_upwards [slow_near hc hd h₁ h₂] with w hw
  exact slow_period hc hu hv hl he hw.1 hw.2

theorem generic_visible (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ exceptions hc)
    (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) :
    F z.1 = G z.1 := by
  apply force_of_gradient hu hv z.1
  apply flat_patch hc hd (z := z) (hu.diff.sub hv.diff) hh
  filter_upwards [slow_near hc hd h₁ h₂] with w hw
  exact slow_period hc hu hv hl he hw.1 hw.2

theorem endpoints (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ exceptions hc)
    (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) :
    F z.1 = G z.1 ∧ F (hc.atTime h z).1 = G (hc.atTime h z).1 := by
  refine ⟨generic_visible hc hd hu hv hh hl he h₁ h₂,?_⟩
  apply generic_visible hc hd hu hv hh hl he (z := rev (hc.atTime h z))
  · simpa [rev,kinetic] using h₂
  · rw [reversible hc hd h z]
    simpa [rev,kinetic] using h₁

/-- At a fixed launch point any sufficiently short individual nonzero
time works, uniformly over all competing models and schedules. -/
theorem local_short (hc : Complete F) (hd : ContDiff ℝ 1 F) (hu : Work F U)
    (x : X) (hb : 0 < B) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ (G : X → X) (V : X → ℝ) (L M : Set ℝ),
      Work G V → h ∈ closure L → capped F L B = capped G M B → F x = G x := by
  let z := (x, (0:X))
  have hk : Continuous (fun t => kinetic (hc.atTime t z).2) := by
    have hp : Continuous (fun t => hc.atTime t z) :=
      continuous_iff_continuousAt.mpr fun t => (hc.solves z t).continuousAt
    unfold kinetic
    fun_prop
  have h₀ : kinetic (hc.atTime 0 z).2 < B := by simpa [hc.at_zero,kinetic,z] using hb
  filter_upwards [isolated (linearization hc hd z).1 hd hu 0,
    (hk.continuousAt.eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds] with h hh h₂
  intro G V L M hv hl he
  exact regular_visible hc hd hu hv hh hl he (by simpa [z,kinetic] using hb) h₂

theorem generic_sublevel (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ exceptions hc)
    (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    {m : ℝ} (hm : ∀ y, m ≤ U y) (hx : U x < m+B) : F x = G x := by
  have ha := hc.energy hu h (x,0)
  have h₀ : kinetic (0:X) = 0 := by simp [kinetic]
  apply generic_visible hc hd hu hv hh hl he (z := (x,0))
  · change kinetic (0:X) < B
    linarith only [hm x,hx,h₀]
  · have ha' : kinetic (hc.atTime h (x,0)).2 + U (hc.atTime h (x,0)).1 =
        kinetic (0:X) + U x := ha
    linarith only [ha',hm (hc.atTime h (x,0)).1,hx,h₀]

theorem one_visible_analytic (hc : Complete F) (hd : AnalyticOnNhd ℝ F univ)
    (hd' : AnalyticOnNhd ℝ G univ) (hu : Work F U) (hv : Work G V)
    (hh : h ∉ exceptions hc) (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) : F = G := by
  refine hd.eq_of_eventuallyEq hd' (z₀ := z.1) ?_
  have hf : Tendsto (fun x => (x,z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hf.eventually (slow_near hc hd.contDiff h₁ h₂)] with x hx
  exact generic_visible hc hd.contDiff hu hv hh hl he (z := (x,z.2)) hx.1 hx.2

theorem generic_analytic (hc : Complete F) (hd : AnalyticOnNhd ℝ F univ)
    (hd' : AnalyticOnNhd ℝ G univ) (hu : Work F U) (hv : Work G V)
    (hm : BddBelow (range U)) (hh : h ∉ exceptions hc) (hl : h ∈ closure L)
    (hb : 0 < B) (he : capped F L B = capped G M B) : F = G := by
  let m := ⨅ x, U x
  obtain ⟨x,hx⟩ := exists_lt_of_ciInf_lt (f := U) (show m < m+B from lt_add_of_pos_right _ hb)
  refine hd.eq_of_eventuallyEq hd' (z₀ := x) ?_
  filter_upwards [hu.diff.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact generic_sublevel hc hd.contDiff hu hv hh hl he (ciInf_le hm) hy

assert_kernel_only slow_near
assert_kernel_only regular_visible
assert_kernel_only generic_visible
assert_kernel_only endpoints
assert_kernel_only local_short
assert_kernel_only generic_sublevel
assert_kernel_only one_visible_analytic
assert_kernel_only generic_analytic

end TetraStereo.Engine.RingSaddle.Passage.Census
end
