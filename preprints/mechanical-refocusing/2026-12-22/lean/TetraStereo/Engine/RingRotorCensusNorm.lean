import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusDirection

/-!
# Exact force error from one generic time

The same exceptional set works simultaneously for every error bound,
trial potential, pair of open sets, and kinetic cap. The test observes
four directional costs and the positions involved.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U V : X → ℝ} {F G : X → X} {L : Set ℝ} {S : Spectrum X}
  {h B C : ℝ} {x : X} {A D : Set X}

/-- By reversibility, these are precisely the destinations accessible
from A in time h with both endpoint kinetic energies below B. -/
def visible (hc : Complete F) (h : ℝ) (A : Set X) (B : ℝ) :=
  {x | ∃ v, (hc.atTime h (x,v)).1 ∈ A ∧ kinetic v < B ∧ kinetic (hc.atTime h (x,v)).2 < B}

/-- Sources may lie outside the destination patch. Taking A = D gives
the original test on a single patch. -/
def Costs (S : Spectrum X) (A D : Set X) (B C : ℝ) (V : X → ℝ) :=
  ∀ a ∈ A, ∀ x ∈ D, ∀ y ∈ D, link S B a x → link S B a y →
    ‖(bias S a y - bias S a x) - (V y - V x)‖ ≤ C * ‖y-x‖

omit [InnerProductSpace ℝ X] in
theorem costs_iff (hs : Reversible S U) :
    Costs S A D B C V ↔ Comparisons S A D B C (U-V) := by
  have hd {z x y : X} (p : link S B z x) (q : link S B z y) :
      (bias S z y - bias S z x) - (V y - V x) = (U - V) y - (U - V) x := by
    rw [bias,bias,hs.difference q.1,hs.difference p.1,Pi.sub_apply,Pi.sub_apply]
    ring
  constructor
  · intro e a ha x hx y hy p q
    rw [← hd p q]
    exact e a ha x hx y hy p q
  · intro e a ha x hx y hy p q
    rw [hd p q]
    exact e a ha x hx y hy p q

theorem costs_of_bound (hu : Work F U) (hv : Work G V)
    (hd : Convex ℝ D) (hb : ∀ x ∈ D, ‖F x - G x‖ ≤ C) (L : Set ℝ) (A : Set X) (B : ℝ) :
    Costs (limit (travel F L)) A D B C V := by
  rw [costs_iff (hu.limit L)]
  intro _ _ x hx y hy _ _
  refine hd.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hu.minus hv).diff z) ?_ hx hy
  intro z hz
  rw [((hu.minus hv) z).fderiv,innerSL_apply_norm,norm_neg]
  exact hb z hz

variable [FiniteDimensional ℝ X]

theorem visible_open (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (ha : IsOpen A) (h B : ℝ) : IsOpen (visible hc h A B) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨v,hy,h₁,h₂⟩
  have hv : Continuous (fun z : X => hc.atTime h (z,v)) :=
    (hc.at_continuous hd h).comp (continuous_id.prodMk continuous_const)
  have hk : Continuous (fun z : X => kinetic (hc.atTime h (z,v)).2) :=
    (hv.snd.norm.pow 2).div_const 2
  filter_upwards [hv.fst.continuousAt.eventually (ha.mem_nhds hy),
    hk.continuousAt.eventually (gt_mem_nhds h₂)] with y hy' hk'
  exact ⟨v,hy',h₁,hk'⟩

theorem force_bound (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ exceptions hc) (hl : h ∈ closure L)
    (he : Costs (limit (travel F L)) A D B C V)
    (ha : IsOpen A) (ho : IsOpen D) (hp : 0 ≤ C)
    (hx : x ∈ D) (hs : x ∈ visible hc h A B) : ‖F x - G x‖ ≤ C := by
  obtain ⟨v,hy,h₁,h₂⟩ := hs
  have hb : ‖fderiv ℝ (U-V) x‖ ≤ C := generic_bound hc hd hu
    (hu.minus hv).diff hh hl ((costs_iff (hu.limit L)).mp he) ha ho hp (z := (x,v))
    hy hx h₁ h₂
  rw [((hu.minus hv) x).fderiv,innerSL_apply_norm,norm_neg] at hb
  exact hb

theorem force_norm_from (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ exceptions hc) (hl : h ∈ closure L)
    (ha : IsOpen A) (ho : IsOpen D) (hc' : Convex ℝ D) (hp : 0 ≤ C)
    (hs : D ⊆ visible hc h A B) :
    Costs (limit (travel F L)) A D B C V ↔ ∀ x ∈ D, ‖F x - G x‖ ≤ C :=
  ⟨fun he _ hx => force_bound hc hd hu hv hh hl he ha ho hp hx (hs hx),
    fun hb => costs_of_bound hu hv hc' hb L A B⟩

theorem force_norm (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ exceptions hc) (hl : h ∈ closure L)
    (ho : IsOpen D) (hc' : Convex ℝ D) (hp : 0 ≤ C) (hs : D ⊆ visible hc h D B) :
    Tests (limit (travel F L)) D B C V ↔ ∀ x ∈ D, ‖F x - G x‖ ≤ C :=
  force_norm_from hc hd hu hv hh hl ho ho hc' hp hs

theorem force_at (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hg : ContinuousAt G x)
    (hh : h ∉ exceptions hc) (hl : h ∈ closure L)
    (ha : IsOpen A) (hp : 0 ≤ C) (hs : x ∈ visible hc h A B) :
    ‖F x - G x‖ ≤ C ↔ ∀ ε > C, ∃ r > (0:ℝ),
      Costs (limit (travel F L)) A (Metric.ball x r) B ε V := by
  constructor
  · intro hb ε he
    have hx := (hd.continuous.continuousAt.sub hg).norm.eventually
      (gt_mem_nhds (hb.trans_lt he))
    obtain ⟨r,hr,hh'⟩ := Metric.eventually_nhds_iff.mp hx
    exact ⟨r,hr,costs_of_bound hu hv (convex_ball x r) (fun _ hy => (hh' hy).le) L A B⟩
  · intro he
    refine le_of_forall_gt fun ε hε => ?_
    obtain ⟨δ,hδ,hδε⟩ := exists_between hε
    obtain ⟨r,hr,he'⟩ := he δ hδ
    exact (force_bound hc hd hu hv hh hl he' ha Metric.isOpen_ball (hp.trans hδ.le)
      (Metric.mem_ball_self hr) hs).trans_lt hδε

assert_kernel_only costs_iff
assert_kernel_only costs_of_bound
assert_kernel_only visible_open
assert_kernel_only force_bound
assert_kernel_only force_norm_from
assert_kernel_only force_norm
assert_kernel_only force_at

end TetraStereo.Engine.RingSaddle.Passage.Census
end
