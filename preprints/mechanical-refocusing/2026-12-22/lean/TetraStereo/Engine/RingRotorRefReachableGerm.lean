import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReachableStability

/-!
# A single report germ identifies the force on a neighborhood

At equilibrium the report is centered at the same position twice and zero
budget. The rival may use a different schedule. A nontrivial quiet subspace
gives one rival with the same global observation and a different force germ
at every position.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B : ℝ} {x p : X} {D : Set X}
  {A T : X →L[ℝ] X} {n : ℕ}

/-- Without taking derivatives of the rival force, equality of the four-cost
differences gives a locally constant potential offset and equal forces. -/
theorem Reaches.identify (hr : Reaches (Reported (limit (travel F L)) D B) x n)
    (hu : Work F U) (hv : Work G V) (he : PairError (limit (travel F L)) D B 0 V) :
    (∀ᶠ y in 𝓝 x, (U-V) y = (U-V) x) ∧ F =ᶠ[𝓝 x] G := by
  have h : (U-V) =ᶠ[𝓝 x] fun _ => (U-V) x := by
    filter_upwards [hr.stability (hu.limit L) he le_rfl] with y hy
    simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using hy
  refine ⟨h,?_⟩
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact force_of_gradient hu hv y ((hasFDerivAt_const (𝕜 := ℝ) ((U-V) x) y).congr_of_eventuallyEq hy).fderiv

variable [FiniteDimensional ℝ X]

theorem Refocus.Split.one_admitted (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (hl : h ∈ closure L)
    (hx : D ∈ 𝓝 x) (hy : D ∈ 𝓝 (r.complete.atTime h (x,p)).1)
    (hp : kinetic p < B) (hv : kinetic (r.complete.atTime h (x,p)).2 < B)
    (hg : Work G V) (he : LocalView F G L M D B) :
    (∀ᶠ y in 𝓝 x, (U-V) y = (U-V) x) ∧ F =ᶠ[𝓝 x] G :=
  (r.reaches_reported ha hh hq hl hx hy hp hv).identify r.work hg (he.zero_error r.work hg)

theorem Refocus.Split.germ_force (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (hl : h ∈ closure L) (hx : F x = 0)
    (hg : Work G V) (he : SameGerm F G L M x) :
    (∀ᶠ y in 𝓝 x, (U-V) y = (U-V) x) ∧ F =ᶠ[𝓝 x] G := by
  obtain ⟨b,hb,hv⟩ := he.localize
  exact (r.reaches_rest_reports ha hh hq hl hx (Metric.ball_mem_nhds x hb) hb).identify
    r.work hg (hv.zero_error r.work hg)

/-- The competitor is complete, smooth to first order and uses the same
schedule. Its force disagrees on every open set. -/
theorem Refocus.Split.other_germs (r : Split F U A T) (hq : quiet A T (closure L) ≠ ⊥) :
    ∃ (G : X → X) (V : X → ℝ), Complete G ∧ ContDiff ℝ 1 G ∧ Work G V ∧
      travel F L = travel G L ∧ ∀ x, ¬ F =ᶠ[𝓝 x] G := by
  obtain ⟨G,V,hg,P,hv,hd,_,_,he,hr,_,ht⟩ := r.saturate L
  refine ⟨G,V,hg,hd,hv,ht,fun x hx => hq ?_⟩
  have hk : (P.ker : Set X) ∈ 𝓝 x := by
    filter_upwards [hx] with y hy
    change P y = 0
    rw [← he,hy,sub_self]
  have htop : P.ker = ⊤ :=
    P.ker.eq_top_of_nonempty_interior' ⟨x,mem_interior_iff_mem_nhds.mpr hk⟩
  rw [← hr]
  refine bot_unique ?_
  rintro _ ⟨y,rfl⟩
  exact show y ∈ P.ker by rw [htop]; trivial

/-- Exact equivalence at one positive lag. The forward direction quantifies
over all gradient competitors and all schedules. -/
theorem Refocus.Split.germ_force_iff (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hx : F x = 0) :
    quiet A T {h} = ⊥ ↔ ∀ (G : X → X) (V : X → ℝ) (M : Set ℝ),
      Work G V → SameGerm F G {h} M x → F =ᶠ[𝓝 x] G := by
  refine ⟨fun _hq _ _ _ hg he =>
    (r.germ_force ha hh _hq (subset_closure (mem_singleton h)) hx hg he).2,fun hall => ?_⟩
  by_contra no
  obtain ⟨G,V,_,_,hg,ht,hn⟩ := r.other_germs (L := {h}) (by rwa [closure_singleton])
  have he : observation F {h} = observation G {h} := by unfold observation; rw [ht]
  exact hn x (hall G V {h} hg (Eventually.of_forall fun p => by rw [he]))

theorem Refocus.Split.accessible_iff_germ (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hx : F x = 0) (y : X) :
    attainable (Arrival F h) y = univ ↔ ∀ (G : X → X) (V : X → ℝ) (M : Set ℝ),
      Work G V → SameGerm F G {h} M x → F =ᶠ[𝓝 x] G :=
  (r.accessible_iff ha hh y).trans (r.germ_force_iff ha hh hx)

assert_kernel_only Reaches.identify
assert_kernel_only Refocus.Split.one_admitted
assert_kernel_only Refocus.Split.germ_force
assert_kernel_only Refocus.Split.other_germs
assert_kernel_only Refocus.Split.germ_force_iff
assert_kernel_only Refocus.Split.accessible_iff_germ

end TetraStereo.Engine.RingSaddle.Passage
end
