import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefDelta
import TetraStereo.Engine.RingRotorRefCutoff
import TetraStereo.Engine.RingRotorRefMatch

/-!
# Jets through order three recover the sampled resonances

On a resonant axis every launch from zero has zero position reading.
For a cubic system every direction outside its own resonant space
has a witness at order one or three. A common jet excludes either witness.
Testing an initial displacement along a competing axis also identifies
the cosine on every nonorthogonal overlap, even for distinct eigenbases.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Census
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F G : X → X} {U V : X → ℝ} {A T P S H K : X →L[ℝ] X}
  {N M : ℝ → X → X} {L : Set ℝ} {h k j : ℝ} {d e : X}
  {hc : Complete F} {hg : Complete G} {n : ℕ}

/-- Reading a resonant coordinate at the unsigned lag yields the original
cosine, by reversing the motion when the lag is negative. -/
theorem Refocus.Axis.reads_absolute (u : Axis F d k) (hs : Real.sin (k*h) = 0) :
    Reads F d |h| (Real.cos (k*h)) := by
  rcases le_total 0 h with hp | hn
  · rw [abs_of_nonneg hp]
    exact u.reads hs
  rw [abs_of_nonpos hn]
  intro q v m
  simpa only [zero_sub,sub_zero] using u.reads hs _ _ (m.reverse 0)

/-- A displacement along an axis adds its cosine to the original trajectory.
The origin need not itself be stationary. -/
theorem Refocus.Axis.cosine_shift (u : Axis F d k) (hc : Complete F)
    (hf : ContDiff ℝ 1 F) (a t : ℝ) :
    (hc.atTime |t| (a • d,0)).1 = (hc.atTime |t| (0,0)).1 + (a * Real.cos (k*t)) • d := by
  have m := hc.run (0,0)
  have w := Spring.motion u.positive.ne' a 0
  have b : Motion F
      (fun y => (hc.flow (0,0) y).1 + Spring.position k a 0 y • d)
      (fun y => (hc.flow (0,0) y).2 + Spring.velocity k a 0 y • d) := by
    constructor
    · exact fun y => (m.position y).add ((w.position y).smul_const d)
    · intro y
      rw [u.shift,sub_eq_add_neg,← neg_smul,← neg_mul]
      exact (m.velocity y).add ((w.velocity y).smul_const d)
  have ha : Real.cos (k*|t|) = Real.cos (k*t) := by
    rcases le_total 0 t with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,mul_neg,Real.cos_neg]
  simpa [Complete.atTime,hc.start,Spring.position,Spring.velocity,ha] using
    congrArg Prod.fst (hc.actual hf b |t|)

variable [FiniteDimensional ℝ X]

/-- For matching jets a continuous leading coefficient of a scalar position
difference vanishes at zero. This statement works at any order. -/
theorem jet_reading_zero (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hj : ∀ i ≤ n, iteratedFDeriv ℝ i (hc.atTime h) 0 = iteratedFDeriv ℝ i (hg.atTime h) 0)
    (d : X) (z : X × X) {g : ℝ → ℝ} (hcont : Continuous g)
    (he : ∀ a : ℝ, ⟪d,(hc.atTime h (a • z)).1⟫_ℝ - ⟪d,(hg.atTime h (a • z)).1⟫_ℝ =
      a ^ n * g a) : g 0 = 0 := by
  have ht := jet_sub_ray (hc.analytic_atTime hf h).contDiff (hg.analytic_atTime hG h).contDiff hj z
  have hs := ((innerSL ℝ d).continuous.tendsto 0).comp ht.fst_nhds
  rw [map_zero] at hs
  apply tendsto_nhds_unique (hcont.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := ha
  rw [Function.comp_apply,Prod.smul_fst,Prod.fst_sub,innerSL_apply_apply,real_inner_smul_right,
    inner_sub_right,he,inv_mul_cancel_left₀ (pow_ne_zero n ha')]

private theorem no_order_of_jet (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hj : ∀ i ≤ 3, iteratedFDeriv ℝ i (hc.atTime h) 0 = iteratedFDeriv ℝ i (hg.atTime h) 0)
    (hz : ∀ p, ⟪d,(hg.atTime h (0,p)).1⟫_ℝ = 0) (hn : n ≤ 3) :
    ¬ShowsOrder hc h d n := by
  rintro ⟨p,g,hg',hne,hp⟩
  apply hne
  apply jet_reading_zero (n := n) hf hG (fun i hi => hj i (hi.trans hn)) d (0,p) hg'
  intro a
  simp only [Prod.smul_mk,smul_zero,hp,hz,sub_zero]

/-- Each resonant generator of the second system belongs to the first
resonant space. Only the first system needs the cubic escape property. -/
theorem Cubic.resonant_le_of_jet (c : Cubic F H A T N)
    (r : Split F U A T) (s : Split G V P S)
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, ∀ i ≤ 3, iteratedFDeriv ℝ i (r.complete.atTime |t|) 0 =
      iteratedFDeriv ℝ i (s.complete.atTime |t|) 0) :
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
  · exact no_order_of_jet hf hG (hj t ht) hz (by decide : 1 ≤ 3) ho
  · exact no_order_of_jet hf hG (hj t ht) hz le_rfl ho

/-- The sampled resonant subspace is fixed already by the third jet. -/
theorem Refocus.Split.resonantSpace_of_third_jet (r : Split F U A T) (s : Split G V P S)
    (c : Cubic F H A T N) (b : Cubic G K P S M)
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, ∀ i ≤ 3, iteratedFDeriv ℝ i (r.complete.atTime |t|) 0 =
      iteratedFDeriv ℝ i (s.complete.atTime |t|) 0) :
    resonantSpace A T L = resonantSpace P S L :=
  le_antisymm (b.resonant_le_of_jet s r hG hf hl hn (fun t ht i hi => (hj t ht i hi).symm))
    (c.resonant_le_of_jet r s hf hG hl hn hj)

/-- One first jet fixes the cosine of any rival axis overlapping a resonant
axis. Subtracting the common zero-launch reading avoids requiring either
force to vanish at zero. The second axis need not be resonant a priori. -/
theorem Refocus.Axis.overlap_of_first_jet (u : Axis F d k) (v : Axis G e j)
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hs : Real.sin (k*h) = 0) (hne : ⟪d,e⟫_ℝ ≠ 0)
    (hj : ∀ i ≤ 1, iteratedFDeriv ℝ i (hc.atTime |h|) 0 =
      iteratedFDeriv ℝ i (hg.atTime |h|) 0) :
    Real.cos (k*h) = Real.cos (j*h) := by
  have read (x : X) : ⟪d,(hc.atTime |h| (x,0)).1⟫_ℝ = Real.cos (k*h) * ⟪d,x⟫_ℝ := by
    simpa only [Complete.atTime,hc.start] using u.reads_absolute hs _ _ (hc.run (x,0))
  have h₀ : hc.atTime |h| (0,0) = hg.atTime |h| (0,0) := by
    exact congrArg (fun B : (X × X) [×0]→L[ℝ] (X × X) => B 0) (hj 0 (by decide))
  have eq : (Real.cos (k*h) - Real.cos (j*h)) * ⟪d,e⟫_ℝ = 0 := by
    apply jet_reading_zero hf hG hj d (e,0)
      (continuous_const (y := (Real.cos (k*h) - Real.cos (j*h)) * ⟪d,e⟫_ℝ))
    intro a
    rw [Prod.smul_mk,smul_zero,read,v.cosine_shift hg hG.contDiff,inner_add_right,← h₀,
      read,inner_zero_right,real_inner_smul_right,real_inner_smul_right,pow_one]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hne)

/-- The two resonance clauses of the spectral criterion, ready for use
with seventh-order phase agreement at each absolute lag. -/
theorem Refocus.Split.resonance_of_jets (r : Split F U A T) (s : Split G V P S)
    (c : Cubic F H A T N) (b : Cubic G K P S M)
    (hf : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SameJet (r.complete.atTime |t|) (s.complete.atTime |t|)) :
    resonantSpace A T L = resonantSpace P S L ∧
      ∀ d k e j, Resonance A T L d k → Resonance P S L e j →
        ⟪d,e⟫_ℝ ≠ 0 → ∀ t ∈ L, Real.cos (k*t) = Real.cos (j*t) := by
  refine ⟨r.resonantSpace_of_third_jet s c b hf hG hl hn
    (fun t ht i hi => hj t ht i (hi.trans (by decide))),?_⟩
  intro d k e j u v hne t ht
  exact (r.axis _ _ u).overlap_of_first_jet (hc := r.complete) (hg := s.complete)
    (s.axis _ _ v) hf hG (u.times t ht) hne (fun i hi => hj t ht i (hi.trans (by decide)))

assert_kernel_only Refocus.Axis.reads_absolute
assert_kernel_only Refocus.Axis.cosine_shift
assert_kernel_only jet_reading_zero
assert_kernel_only Cubic.resonant_le_of_jet
assert_kernel_only Refocus.Split.resonantSpace_of_third_jet
assert_kernel_only Refocus.Axis.overlap_of_first_jet
assert_kernel_only Refocus.Split.resonance_of_jets

end TetraStereo.Engine.RingSaddle.Passage
end
