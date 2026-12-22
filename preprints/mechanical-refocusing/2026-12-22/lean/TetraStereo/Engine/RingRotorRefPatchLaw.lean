import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReachableReports
import TetraStereo.Engine.RingRotorRefModeProjection

/-!
# Hidden force components from a single open patch

An invariant potential on a patch of reverse launches annihilates every
reverse velocity variation there. Reciprocity gives the corresponding
kernel directions at forward launches. Analytic continuation along each
kick line then puts the missed force in the quiet subspace.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G H : X → X} {U V W : X → ℝ} {L M : Set ℝ} {h B : ℝ} {x p : X} {z : X × X}
  {D : Set X} {A T : X →L[ℝ] X}

/-- Differentiate a position invariant at the reversed launch. Reciprocity
places the force of the invariant in the forward velocity kernel. -/
theorem vertical_of_invariant (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hw : Work H W)
    (ho : ∀ᶠ w in 𝓝 (rev (hc.atTime h z)), W (hc.atTime h w).1 = W w.1) :
    verticalBlock hc h z (H z.1) = 0 := by
  let w := rev (hc.atTime h z)
  let v := verticalBlock hc h z (H z.1)
  have a := (hw (hc.atTime h w).1).comp w ((Census.linearization hc hd w).2 h).hasFDerivAt.fst
  have b := (hw w.1).comp w hasFDerivAt_fst
  have e : (W ∘ fun u => (hc.atTime h u).1) =ᶠ[𝓝 w] W ∘ Prod.fst := ho
  have k : ⟪-H (hc.atTime h w).1,verticalBlock hc h w v⟫_ℝ = ⟪-H w.1,(0:X)⟫_ℝ :=
    DFunLike.congr_fun ((a.congr_of_eventuallyEq e.symm).unique b) (0,v)
  have hwz := congrArg Prod.fst (Census.reversible hc hd h z)
  change (hc.atTime h w).1 = z.1 at hwz
  rw [hwz,inner_neg_left,inner_zero_right,neg_eq_zero,real_inner_comm,
    reciprocity hc hd hu h z (H z.1) v] at k
  exact inner_self_eq_zero.mp k

/-- Only the reference force has to be analytic. The invariant needs a
gradient, with no continuity hypothesis on that gradient. -/
theorem Refocus.Split.hidden_of_invariant (r : Split F U A T)
    (ha : AnalyticOnNhd ℝ F univ) (hh : 0 < h) (hw : Work H W)
    (ho : ∀ᶠ w in 𝓝 (rev (r.complete.atTime h (x,p))),
      W (r.complete.atTime h w).1 = W w.1) :
    ∀ᶠ y in 𝓝 x, H y ∈ quiet A T {h} := by
  have hc : Continuous (fun z => rev (r.complete.atTime h z)) := by
    have ht := r.complete.at_continuous r.regular h
    exact ht.fst.prodMk ht.snd.neg
  have hk : ∀ᶠ z in 𝓝 (x,p), verticalBlock r.complete h z (H z.1) = 0 :=
    (hc.continuousAt.eventually ho.eventually_nhds).mono fun _ e =>
      vertical_of_invariant r.complete r.regular r.work hw e
  have tx : Tendsto (fun y => (y,p)) (𝓝 x) (𝓝 (x,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [tx.eventually hk.eventually_nhds] with y hy
  have tp : Tendsto (fun u => (y,u)) (𝓝 p) (𝓝 (y,p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact r.quiet_of_flat hh (constant_line r.complete ha (x := y) (p := p) (tp.eventually hy))

/-- An open window of reported trips suffices even if the individual
reference launches are more expensive than the minimum reported costs. -/
theorem Refocus.Split.hidden_of_window (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hv : Work G V) (hh : 0 < h) (he : LocalView F G L M D B)
    (ho : ∀ᶠ w in 𝓝 (rev (r.complete.atTime h (x,p))),
      Reported (limit (travel F L)) D B w.1 (r.complete.atTime h w).1) :
    ∀ᶠ y in 𝓝 x, F y - G y ∈ quiet A T {h} := by
  refine r.hidden_of_invariant ha hh (r.work.minus hv) (p := p) ?_
  filter_upwards [ho] with w hw
  have e := he.bias_eq r.work hv hw.1 hw.2.1 hw.2.2
  rw [bias,(r.work.limit L).difference hw.2.2.1] at e
  simp only [Pi.sub_apply]
  linarith only [e]

/-- Interior endpoints and strict kinetic bounds on both ends of a single
trip produce the required open window. -/
theorem Refocus.Split.hidden_of_admitted (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hv : Work G V) (hl : h ∈ closure L) (hh : 0 < h)
    (hx : D ∈ 𝓝 x) (hy : D ∈ 𝓝 (r.complete.atTime h (x,p)).1)
    (hp : kinetic p < B) (hq : kinetic (r.complete.atTime h (x,p)).2 < B)
    (he : LocalView F G L M D B) : ∀ᶠ y in 𝓝 x, F y - G y ∈ quiet A T {h} :=
  r.hidden_of_window ha hv hh he (Reported.window r.complete r.regular r.work hl hx hy hp hq)

/-- At equilibrium one report germ constrains all nearby force differences. -/
theorem Refocus.Split.local_hidden (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hv : Work G V) (hx : F x = 0) (hl : h ∈ closure L) (hh : 0 < h)
    (he : SameGerm F G L M x) : ∀ᶠ y in 𝓝 x, F y - G y ∈ quiet A T {h} := by
  obtain ⟨b,hb,he'⟩ := he.localize
  have hd := Metric.ball_mem_nhds x hb
  have hk : kinetic (0:X) < b := by simpa [kinetic] using hb
  exact r.hidden_of_admitted ha hv hl hh hd (p := 0)
    (by rw [still r.complete r.regular hx]; exact hd) hk
    (by rw [still r.complete r.regular hx]; exact hk) he'

/-- Analytic continuation of the two projected forces through the whole
space preserves a local linear constraint on their difference. -/
theorem Refocus.hidden_of_near {P : Submodule ℝ X}
    (ha : AnalyticOnNhd ℝ F univ) (hg : AnalyticOnNhd ℝ G univ)
    (he : ∀ᶠ y in 𝓝 x, F y - G y ∈ P) : ∀ y, F y - G y ∈ P := by
  have hp := (outside P).analyticOnNhd univ
  have e : (outside P ∘ F) =ᶠ[𝓝 x] outside P ∘ G := he.mono fun _ h => outside_eq.mpr h
  have eq := (hp.comp ha (mapsTo_univ _ _)).eq_of_eventuallyEq (hp.comp hg (mapsTo_univ _ _)) e
  exact fun y => outside_eq.mp (congrFun eq y)

/-- For analytic competitors the local constraint holds everywhere. -/
theorem Refocus.Split.global_hidden (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hv : Work G V) (hg : AnalyticOnNhd ℝ G univ)
    (hx : F x = 0) (hl : h ∈ closure L) (hh : 0 < h) (he : SameGerm F G L M x) :
    ∀ y, F y - G y ∈ quiet A T {h} :=
  hidden_of_near ha hg (r.local_hidden ha hv hx hl hh he)

assert_kernel_only vertical_of_invariant
assert_kernel_only Refocus.Split.hidden_of_invariant
assert_kernel_only Refocus.Split.hidden_of_window
assert_kernel_only Refocus.Split.hidden_of_admitted
assert_kernel_only Refocus.Split.local_hidden
assert_kernel_only Refocus.hidden_of_near
assert_kernel_only Refocus.Split.global_hidden

end TetraStereo.Engine.RingSaddle.Passage
end
