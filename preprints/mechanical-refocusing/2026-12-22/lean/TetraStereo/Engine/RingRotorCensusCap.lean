import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusNewton
import TetraStereo.Engine.RingRotorPassVisible
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A single generic time with a strict kinetic budget

A finite slow region invariant at the chosen time suffices to recover
force components throughout its support. Any energy sublevel below a
global lower bound plus the cap is such a region. Global analytic force
fields are then determined on the whole configuration space.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U V : X → ℝ} {F G : X → X} {L M : Set ℝ} {h B : ℝ}
  {z : X × X} {x u : X} {S : Set (X × X)}

theorem slow_period (hc : Complete F) (hu : Work F U) (hv : Work G V)
    (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) :
    (U-V) (hc.atTime h z).1 = (U-V) z.1 := by
  have hk : Continuous (fun t => hc.atTime t z) :=
    continuous_iff_continuousAt.mpr fun t => (hc.solves z t).continuousAt
  let A := {t | kinetic (hc.atTime t z).2 < B}
  have ha : IsOpen A := isOpen_lt
    ((hk.snd.norm.pow 2).div_const 2) continuous_const
  have hh : h ∈ closure (L ∩ A) := ha.closure_inter ⟨hl,h₂⟩
  apply closure_minimal _ (isClosed_eq ((hu.diff.sub hv.diff).continuous.comp hk.fst)
    (continuous_const (y := (U-V) z.1))) hh
  rintro t ⟨ht,ht'⟩
  have h' := (hc.run z).tied hu hv he ht (by rw [hc.start]; exact h₁) ht'
  rw [hc.start] at h'
  exact h'

theorem component (hc : Complete F) (hu : Work F U) (hv : Work G V)
    (hi : ∀ t, (U-V) (hc.atTime t z).1 = (U-V) z.1) :
    ⟪F z.1,z.2⟫_ℝ = ⟪G z.1,z.2⟫_ℝ := by
  have he : (U-V) ∘ (fun t => (hc.flow z t).1) = fun _ => (U-V) z.1 := funext hi
  have hd := ((hu (hc.flow z 0).1).sub (hv _)).comp_hasDerivAt 0 ((hc.run z).position 0)
  rw [he] at hd
  have hh := hd.unique (hasDerivAt_const 0 _)
  simpa only [hc.start,ContinuousLinearMap.sub_apply,innerSL_apply_apply,inner_neg_left,
    sub_eq_zero,neg_inj] using hh

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The phase region may depend on h. A bound on the speed between
sampled instants is unnecessary. -/
theorem slow_support (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ bad hc hd)
    (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    (hs : MeasurableSet S) (hm : volume S ≠ ⊤)
    (hi : ∀ w, hc.atTime h w ∈ S ↔ w ∈ S)
    (hb : ∀ w ∈ S, kinetic w.2 < B) (hz : z ∈ (volume.restrict S).support) :
    ⟪F z.1,z.2⟫_ℝ = ⟪G z.1,z.2⟫_ℝ := by
  refine component hc hu hv fun t => ?_
  exact fixed_restrict (φ := newton hc hd) (μ := volume) hh hs hm hi
    ((hu.diff.sub hv.diff).continuous.comp continuous_fst)
    (fun w hw => slow_period hc hu hv hl he (hb w hw) (hb _ ((hi w).mpr hw))) t hz

/-- A positive-volume section in the support suffices, even if this
section has empty interior. -/
theorem slow_section (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ bad hc hd)
    (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    (hs : MeasurableSet S) (hm : volume S ≠ ⊤)
    (hi : ∀ w, hc.atTime h w ∈ S ↔ w ∈ S)
    (hb : ∀ w ∈ S, kinetic w.2 < B)
    (hx : 0 < volume {v : X | (x,v) ∈ (volume.restrict S).support}) : F x = G x := by
  let K := LinearMap.ker ((innerSL ℝ (F x) - innerSL ℝ (G x)).toLinearMap)
  have hk : K = ⊤ := by
    by_contra hn
    apply hx.not_ge
    rw [← Measure.addHaar_submodule volume K hn]
    apply measure_mono
    intro v hv'
    exact sub_eq_zero.mpr (slow_support hc hd hu hv hh hl he hs hm hi hb hv')
  refine ext_inner_right ℝ fun v => sub_eq_zero.mp ?_
  have h' : v ∈ K := by rw [hk]; trivial
  exact h'

theorem slow_open (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ bad hc hd)
    (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    (hs : IsOpen S) (hm : volume S ≠ ⊤)
    (hi : ∀ w, hc.atTime h w ∈ S ↔ w ∈ S)
    (hb : ∀ w ∈ S, kinetic w.2 < B) (hx : (x,u) ∈ S) : F x = G x := by
  apply slow_section hc hd hu hv hh hl he hs.measurableSet hm hi hb
  have ho := hs.preimage (show Continuous (fun v : X => (x,v)) by fun_prop)
  refine (ho.measure_pos volume ⟨u,hx⟩).trans_le (measure_mono ?_)
  intro v hv'
  exact Measure.interior_inter_support ⟨by rw [hs.interior_eq]; exact hv',by
    rw [Measure.support_eq_univ]; trivial⟩

/-- It suffices to have finite phase volume below this particular energy. -/
theorem sublevel (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ bad hc hd)
    (hl : h ∈ closure L) (he : capped F L B = capped G M B)
    {m : ℝ} (hm : ∀ y, m ≤ U y) (hf : volume (shell U (m+B)) ≠ ⊤)
    (hx : U x < m+B) : F x = G x := by
  refine slow_open hc hd hu hv hh hl he (hu.open_shell (m+B)) hf ?_ ?_ (u := 0) ?_
  · intro w
    simp only [shell,mem_setOf_eq,hc.energy hu]
  · intro w hw
    change kinetic w.2 + U w.1 < m+B at hw
    linarith only [hw,hm w.1]
  · simpa [shell,kinetic] using hx

/-- For analytic force fields and a bounded-below confining potential,
any positive cap and one generic time suffice for global identification. -/
theorem analytic (hc : Complete F) (hd : AnalyticOnNhd ℝ F univ)
    (hd' : AnalyticOnNhd ℝ G univ) (hu : Work F U) (hv : Work G V)
    (hf : Confined U) (hm : BddBelow (range U))
    (hh : h ∉ bad hc hd.contDiff) (hl : h ∈ closure L)
    (hb : 0 < B) (he : capped F L B = capped G M B) : F = G := by
  let m := ⨅ x, U x
  obtain ⟨x,hx⟩ := exists_lt_of_ciInf_lt (f := U) (show m < m+B from lt_add_of_pos_right _ hb)
  refine hd.eq_of_eventuallyEq hd' (z₀ := x) ?_
  filter_upwards [hu.diff.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact sublevel hc hd.contDiff hu hv hh hl he (ciInf_le hm) (hf _) hy

assert_kernel_only slow_period
assert_kernel_only component
assert_kernel_only slow_support
assert_kernel_only slow_section
assert_kernel_only slow_open
assert_kernel_only sublevel
assert_kernel_only analytic

end TetraStereo.Engine.RingSaddle.Passage.Census
end
