import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeParity

/-!
# Unlabelled support is equivalent to every labelled sampled phase map

For a fixed schedule the closed support loses neither the association
with individual times nor the velocity part of the sampled dynamics.
The statement is for a split reference and any complete C¹ gradient
competitor. It permits genuine changes to the dynamics between samples.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

variable [FiniteDimensional ℝ X] {p u : ℝ → X} {x y : X}

theorem quiet_ext (ha : A.toLinearMap.IsSymmetric) (hl : h ∈ L) (hn : h ≠ 0)
    (hx : x-y ∈ quiet A T L)
    (he : ∀ d k, Resonance A T L d k → ⟪d,x⟫_ℝ = ⟪d,y⟫_ℝ) : x = y := by
  have inc : quiet A T L ≤ LinearMap.ker (innerSL ℝ (x-y)).toLinearMap := by
    rw [quiet_eq_span ha hl hn]
    refine Submodule.span_le.mpr ?_
    rintro d ⟨k,hd⟩
    change ⟪x-y,d⟫_ℝ = 0
    rw [real_inner_comm,inner_sub_right,he d k hd,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪x-y,x-y⟫_ℝ = 0 from inc hx))

theorem Split.sampled (r : Split F U A T) (hg : Complete G)
    (hd : ContDiff ℝ 1 G) (hv : Work G V) (he : observation F L = observation G L)
    (m : Motion F q v) (n : Motion G p u) (hx : q 0 = p 0) (hy : v 0 = u 0)
    (hl : h ∈ L) : q h = p h ∧ v h = u h := by
  by_cases hn : h = 0
  · exact hn ▸ ⟨hx,hy⟩
  have ht := subset_closure hl
  have xy := r.hidden_motion ht hn hv he m n hx hy h
  have read (d : X) (k : ℝ) (a : Resonance A T (closure L) d k) :
      Reads F d h (Real.cos (k*h)) ∧ Reads G d h (Real.cos (k*h)) := by
    have ax := r.axis d k a
    exact ⟨ax.reads (a.times h ht),
      ax.lock r.complete (fun t h' => a.times t (subset_closure h')) hg hd he h hl⟩
  constructor
  · apply quiet_ext r.symm ht hn xy.1
    intro d k a
    rw [(read d k a).1 q v m,(read d k a).2 p u n,hx]
  · apply quiet_ext r.symm ht hn xy.2
    intro d k a
    rw [(read d k a).1.velocity m,(read d k a).2.velocity n,hy]

/-- The recovered map includes the velocity at arrival, for each
individual initial velocity, despite losing both from the reports. -/
theorem Split.phase_iff (r : Split F U A T) (hg : Complete G)
    (hd : ContDiff ℝ 1 G) (hv : Work G V) :
    observation F L = observation G L ↔ ∀ t ∈ L, r.complete.atTime t = hg.atTime t := by
  constructor
  · intro he t ht
    funext z
    have a := r.sampled hg hd hv he (r.complete.run z) (hg.run z)
      (by rw [r.complete.start,hg.start]) (by rw [r.complete.start,hg.start]) ht
    exact Prod.ext a.1 a.2
  · intro h
    unfold observation
    rw [phase_travel _ _ r.regular hd h]

omit [FiniteDimensional ℝ X] in
theorem generated_phase (hc : Complete F) (hg : Complete G)
    (hf : ContDiff ℝ 1 F) (hd : ContDiff ℝ 1 G)
    (he : ∀ t ∈ L, hc.atTime t = hg.atTime t) :
    ∀ t ∈ closure (AddSubgroup.closure L : Set ℝ), hc.atTime t = hg.atTime t := by
  have ha (t : ℝ) (ht : t ∈ AddSubgroup.closure L) : hc.atTime t = hg.atTime t := by
    apply AddSubgroup.closure_induction (p := fun s _ => hc.atTime s = hg.atTime s)
      he (by rw [hc.at_zero,hg.at_zero]) _ _ ht
    · intro a b _ _ ea eb
      funext z
      rw [hc.at_add hf,hg.at_add hd,ea,eb]
    · intro a _ ea
      funext z
      have eq := hg.at_reverse hd a z
      rw [← ea] at eq
      calc
        _ = hc.atTime (-a) (hc.atTime a (hg.atTime (-a) z)) := by rw [eq]
        _ = hg.atTime (-a) z := by rw [← hc.at_add hf,add_neg_cancel,hc.at_zero]; rfl
  intro t ht
  funext z
  have cf : Continuous (fun s => hc.atTime s z) :=
    continuous_iff_continuousAt.mpr fun s => (hc.solves z s).continuousAt
  have cg : Continuous (fun s => hg.atTime s z) :=
    continuous_iff_continuousAt.mpr fun s => (hg.solves z s).continuousAt
  exact closure_minimal (fun s hs => congrFun (ha s hs) z) (isClosed_eq cf cg) ht

theorem Split.generated_iff (r : Split F U A T) (hg : Complete G)
    (hd : ContDiff ℝ 1 G) (hv : Work G V) :
    observation F L = observation G L ↔
      ∀ t ∈ closure (AddSubgroup.closure L : Set ℝ), r.complete.atTime t = hg.atTime t := by
  rw [r.phase_iff hg hd hv]
  exact ⟨generated_phase _ _ r.regular hd,fun h t ht =>
    h t (subset_closure (AddSubgroup.subset_closure ht))⟩

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] (s : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X)

theorem mixed_phase_iff (hh : H.toLinearMap.IsSymmetric) (hg : Complete G)
    (hd : ContDiff ℝ 1 G) (hv : Work G V) :
    observation (mixed s e H) L = observation G L ↔
      ∀ t ∈ closure (AddSubgroup.closure L : Set ℝ),
        (mixed_split s e H hh).complete.atTime t = hg.atTime t :=
  (mixed_split s e H hh).generated_iff hg hd hv

assert_kernel_only quiet_ext
assert_kernel_only Split.sampled
assert_kernel_only Split.phase_iff
assert_kernel_only generated_phase
assert_kernel_only Split.generated_iff
assert_kernel_only mixed_phase_iff

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
