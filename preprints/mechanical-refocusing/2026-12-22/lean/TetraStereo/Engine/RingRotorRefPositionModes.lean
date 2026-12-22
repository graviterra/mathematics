import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionData

/-!
# The two resonant spaces from only the position output
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t : ℝ} {hc : Complete F} {hg : Complete G}
  {x y p d : X} {z : X × X} {n : ℕ}
  {A T P H K S : X →L[ℝ] X} {M N : ℝ → X → X}
  {Q R : X × X → X}

variable {e : X} {k j : ℝ}

theorem pos_reading_zero (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hj : ∀ i ≤ n, iteratedFDeriv ℝ i (posMap hc h) 0 = iteratedFDeriv ℝ i (posMap hg h) 0)
    (d : X) (z : X × X) {g : ℝ → ℝ} (hcont : Continuous g)
    (he : ∀ a : ℝ, ⟪d,(hc.atTime h (a • z)).1⟫_ℝ - ⟪d,(hg.atTime h (a • z)).1⟫_ℝ =
      a ^ n * g a) : g 0 = 0 := by
  have ht := jet_sub_ray (posMap_analytic hc hf h).contDiff (posMap_analytic hg hG h).contDiff hj z
  have hs := ((innerSL ℝ d).continuous.tendsto 0).comp ht
  rw [map_zero] at hs
  apply tendsto_nhds_unique (hcont.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := ha
  rw [Function.comp_apply,posMap,posMap,innerSL_apply_apply,real_inner_smul_right,
    inner_sub_right,he,inv_mul_cancel_left₀ (pow_ne_zero n ha')]

private theorem no_order_of_pos (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hj : ∀ i ≤ 3, iteratedFDeriv ℝ i (posMap hc h) 0 = iteratedFDeriv ℝ i (posMap hg h) 0)
    (hz : ∀ p, ⟪d,(hg.atTime h (0,p)).1⟫_ℝ = 0) (hn : n ≤ 3) :
    ¬ShowsOrder hc h d n := by
  rintro ⟨p,g,hg',hne,hp⟩
  apply hne
  apply pos_reading_zero (n := n) hf hG (fun i hi => hj i (hi.trans hn)) d (0,p) hg'
  intro a
  simp only [Prod.smul_mk,smul_zero,hp,hz,sub_zero]

/-- Each resonant generator of the second system belongs to the first
resonant space. Only the first system needs the cubic escape property. -/
theorem Cubic.resonant_le_of_pos (c : Cubic F H A T N)
    (r : Split F U A T) (s : Split G V P S)
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, ∀ i ≤ 3, iteratedFDeriv ℝ i (posMap r.complete |t|) 0 =
      iteratedFDeriv ℝ i (posMap s.complete |t|) 0) :
    resonantSpace P S L ≤ resonantSpace A T L := by
  have hw : quiet A T L = resonantSpace A T L := quiet_eq_span r.symm hl hn T
  rw [← hw]
  refine Submodule.span_le.mpr ?_
  rintro d ⟨k,u⟩
  by_contra hne
  obtain ⟨t,ht,ho⟩ := c.escape r.complete hf r.work hne
  have hz (p : X) : ⟪d,(s.complete.atTime |t| (0,p)).1⟫_ℝ = 0 := by
    simpa only [Complete.atTime,s.complete.start,inner_zero_right,mul_zero] using
      (s.axis _ _ u).reads_absolute (u.times t ht) _ _ (s.complete.run (0,p))
  rcases ho with ho | ho
  · exact no_order_of_pos hf hG (hj t ht) hz (by decide : 1 ≤ 3) ho
  · exact no_order_of_pos hf hG (hj t ht) hz le_rfl ho

/-- The sampled resonant subspace is fixed already by the third jet. -/
theorem Refocus.Split.resonantSpace_of_position_jet (r : Split F U A T) (s : Split G V P S)
    (c : Cubic F H A T N) (b : Cubic G K P S M)
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, ∀ i ≤ 3, iteratedFDeriv ℝ i (posMap r.complete |t|) 0 =
      iteratedFDeriv ℝ i (posMap s.complete |t|) 0) :
    resonantSpace A T L = resonantSpace P S L :=
  le_antisymm (b.resonant_le_of_pos s r hG hf hl hn (fun t ht i hi => (hj t ht i hi).symm))
    (c.resonant_le_of_pos r s hf hG hl hn hj)

/-- One first jet fixes the cosine of any rival axis overlapping a resonant
axis. Subtracting the common zero-launch reading avoids requiring either
force to vanish at zero. The second axis need not be resonant a priori. -/
theorem Refocus.Axis.overlap_of_position_jet (u : Axis F d k) (v : Axis G e j)
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hs : Real.sin (k*h) = 0) (hne : ⟪d,e⟫_ℝ ≠ 0)
    (hj : ∀ i ≤ 1, iteratedFDeriv ℝ i (posMap hc |h|) 0 =
      iteratedFDeriv ℝ i (posMap hg |h|) 0) :
    Real.cos (k*h) = Real.cos (j*h) := by
  have read (x : X) : ⟪d,(hc.atTime |h| (x,0)).1⟫_ℝ = Real.cos (k*h) * ⟪d,x⟫_ℝ := by
    simpa only [Complete.atTime,hc.start] using u.reads_absolute hs _ _ (hc.run (x,0))
  have h₀ : (hc.atTime |h| (0,0)).1 = (hg.atTime |h| (0,0)).1 := by
    exact congrArg (fun B : (X × X) [×0]→L[ℝ] X => B 0) (hj 0 (by decide))
  have eq : (Real.cos (k*h) - Real.cos (j*h)) * ⟪d,e⟫_ℝ = 0 := by
    apply pos_reading_zero hf hG hj d (e,0)
      (continuous_const (y := (Real.cos (k*h) - Real.cos (j*h)) * ⟪d,e⟫_ℝ))
    intro a
    rw [Prod.smul_mk,smul_zero,read,v.cosine_shift hg hG.contDiff,inner_add_right,← h₀,
      read,inner_zero_right,real_inner_smul_right,real_inner_smul_right,pow_one]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hne)

/-- The two resonance clauses of the spectral criterion, ready for use
with restricted position agreement at each absolute lag. -/
theorem Refocus.Split.resonance_of_positions (r : Split F U A T) (s : Split G V P S)
    (c : Cubic F H A T N) (b : Cubic G K P S M)
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SamePositions (posMap r.complete |t|) (posMap s.complete |t|)) :
    resonantSpace A T L = resonantSpace P S L ∧
      ∀ d k e j, Resonance A T L d k → Resonance P S L e j →
        ⟪d,e⟫_ℝ ≠ 0 → ∀ t ∈ L, Real.cos (k*t) = Real.cos (j*t) := by
  refine ⟨r.resonantSpace_of_position_jet s c b hf hG hl hn
    (fun t ht i hi => (hj t ht).1 i (hi.trans (by decide))),?_⟩
  intro d k e j u v hne t ht
  exact (r.axis _ _ u).overlap_of_position_jet (hc := r.complete) (hg := s.complete)
    (s.axis _ _ v) hf hG (u.times t ht) hne (fun i hi => (hj t ht).1 i (hi.trans (by decide)))

assert_kernel_only pos_reading_zero
assert_kernel_only Cubic.resonant_le_of_pos
assert_kernel_only Refocus.Split.resonantSpace_of_position_jet
assert_kernel_only Refocus.Axis.overlap_of_position_jet
assert_kernel_only Refocus.Split.resonance_of_positions

end TetraStereo.Engine.RingSaddle.Passage
end
