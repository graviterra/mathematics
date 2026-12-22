import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReachableLegs

/-!
# A quiet mode confines every finite orbit to two hyperplanes

The obstruction applies even to chains of edges from the closed reports.
Taking the closure of the whole reachable set still gives empty interior.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus
open scoped InnerProductSpace Topology

variable {Y : Type} {S : Y → Y → Prop} {a b : Y} {n : ℕ}

def attainable (S : Y → Y → Prop) (a : Y) := {b | ∃ n, Legs S a n b}

theorem Legs.preserves (e : Legs S a n b) (w : Y → ℝ)
    (hs : ∀ ⦃x y⦄, S x y → w y = w x) : w b = w a := by
  induction e with
  | stay => rfl
  | step _ h ih => exact (hs h).trans ih

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {U : X → ℝ} {L : Set ℝ} {h B : ℝ} {x y d : X} {D W : Set X}
  {R : X → X → Prop} {A T : X →L[ℝ] X}

theorem Arrival.edge (e : Arrival F h x y) (hl : h ∈ L) :
    Edge (limit (travel F L)) x y := by
  obtain ⟨q,v,m,rfl,rfl⟩ := e
  exact Edge.limit ⟨_,q,v,h,m,hl,rfl,rfl,rfl⟩

theorem finite_projection_thin (hd : ⟪d,d⟫_ℝ = 1) {s : Set ℝ} (hs : s.Finite)
    (hp : ∀ y ∈ D, ⟪d,y⟫_ℝ ∈ s) : IsNowhereDense D := by
  let f : X →L[ℝ] ℝ := innerSL ℝ d
  have hc : closure D ⊆ f ⁻¹' s :=
    closure_minimal (fun y hy => hp y hy) (hs.isClosed.preimage f.continuous)
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  have hv : ∀ᶠ z in 𝓝 y, f z ∈ s :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hy) hc
  have he : f =ᶠ[𝓝 y] (fun _ => f y) := finite_locally hs f.continuous.continuousAt hv
  have hz : f = 0 := f.hasFDerivAt.unique
    ((hasFDerivAt_const (𝕜 := ℝ) (f y) y).congr_of_eventuallyEq he)
  exact one_ne_zero (hd.symm.trans (DFunLike.congr_fun hz d))

variable [FiniteDimensional ℝ X]

/-- Arbitrary pooled durations and arbitrary finite chain lengths. -/
theorem Refocus.Split.thin_orbit (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hq : quiet A T L ≠ ⊥)
    (hs : ∀ ⦃x y⦄, R x y → Edge (limit (travel F L)) x y) (x : X) :
    IsNowhereDense (attainable R x) := by
  have hm : ∃ d k, Resonance A T L d k := by
    by_contra no
    have he : {d | ∃ k, Resonance A T L d k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun d hd => no ⟨d,hd⟩
    exact hq (by rw [quiet_eq_span r.symm hl hn,he,Submodule.span_empty])
  obtain ⟨d,k,m⟩ := hm
  have ax := r.axis d k m
  apply finite_projection_thin m.unit ((finite_singleton (-⟪d,x⟫_ℝ)).insert ⟪d,x⟫_ℝ)
  rintro y ⟨n,e⟩
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (e.preserves (fun z => ⟪d,z⟫_ℝ ^ 2)
    fun _ _ h' => sq_eq_sq_iff_eq_or_eq_neg.mpr (Axis.signs ax m.times (hs h')))

/-- Even a neighborhood attainable with an unbounded number of legs rules
out every quiet mode. -/
theorem Refocus.Split.quiet_bot_of_local (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hs : ∀ ⦃x y⦄, R x y → Edge (limit (travel F L)) x y)
    (ha : attainable R x ∈ 𝓝 x) : quiet A T L = ⊥ := by
  by_contra hq
  have he : interior (closure (attainable R x)) = ∅ := r.thin_orbit hl hn hq hs x
  have hi := mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ha subset_closure)
  rw [he] at hi
  exact hi

theorem Refocus.Split.accessible_iff (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (x : X) :
    attainable (Arrival F h) x = univ ↔ quiet A T {h} = ⊥ := by
  constructor
  · intro he
    exact r.quiet_bot_of_local (mem_singleton h) hh.ne'
      (R := Arrival F h) (x := x) (fun _ _ e => e.edge (mem_singleton h)) (by rw [he]; exact univ_mem)
  · intro hq
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨n,e⟩ := r.global_legs ha hh hq x y
    exact ⟨2*n,e⟩

theorem Refocus.Split.safe_iff (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hx : F x = 0) (hD : D ∈ 𝓝 x) (hW : W ∈ 𝓝 0) (hb : 0 < B) :
    attainable (SafeArrival F h D W B) x ∈ 𝓝 x ↔ quiet A T {h} = ⊥ := by
  refine ⟨r.quiet_bot_of_local (mem_singleton h) hh.ne'
    (fun _ _ e => e.arrival.edge (mem_singleton h)),fun hq => ?_⟩
  obtain ⟨n,_,he⟩ := r.safe_legs ha hh hq hx hD hW hb
  exact he.mono fun _ e => ⟨2*n,e⟩

/-- The fixed-lag support reaches every position exactly when the global
unlabelled closed observation determines the force against all gradient rivals. -/
theorem Refocus.Split.accessible_iff_unique (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (x : X) :
    attainable (Arrival F h) x = univ ↔ ¬ ambiguous F {h} := by
  rw [r.accessible_iff ha hh,ambiguous_iff_missed,r.missed_eq,closure_singleton]
  constructor
  · rintro hq ⟨d,hd,hne⟩
    exact hne (by simpa [hq] using hd)
  · intro hn
    by_contra hq
    exact hn (Submodule.exists_mem_ne_zero_of_ne_bot hq)

assert_kernel_only Legs.preserves
assert_kernel_only Arrival.edge
assert_kernel_only finite_projection_thin
assert_kernel_only Refocus.Split.thin_orbit
assert_kernel_only Refocus.Split.quiet_bot_of_local
assert_kernel_only Refocus.Split.accessible_iff
assert_kernel_only Refocus.Split.safe_iff
assert_kernel_only Refocus.Split.accessible_iff_unique

end TetraStereo.Engine.RingSaddle.Passage
end
