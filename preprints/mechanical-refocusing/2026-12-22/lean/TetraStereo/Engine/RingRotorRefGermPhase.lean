import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGermSpectrum

/-!
# The missing information in one stationary germ is exactly the return of the rival resting launch
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

variable {a j t : ℝ}

variable {p₀ : ℝ → X}

theorem Refocus.Split.germ_sampled (r : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ) (hv : Work G V)
    (hf : F x = 0) (he : SameGerm F G L L x)
    (hr : ∀ t ∈ L, (hg.atTime t (x,0)).1 = x)
    (m : Motion F q v) (n : Motion G p₀ u) (hx : q 0 = p₀ 0) (hy : v 0 = u 0)
    (hl : h ∈ L) : q h = p₀ h ∧ v h = u h := by
  by_cases hn : h = 0
  · exact hn ▸ ⟨hx,hy⟩
  have xy := r.same_outside hl hn (r.germ_spectrum af hv ag hf he)
    m n (by simp [hx]) (by simp [hy]) h
  have read (d : X) (k : ℝ) (a : Resonance A T L d k) :
      Reads F d h (Real.cos (k*h)) ∧ Reads G d h (Real.cos (k*h)) := by
    have ax := r.axis d k a
    exact ⟨ax.reads (a.times h hl),
      he.lock ax r.complete a.times hg af ag hf hr h hl⟩
  constructor
  · apply quiet_ext r.symm hl hn xy.1
    intro d k a
    rw [(read d k a).1 q v m,(read d k a).2 p₀ u n,hx]
  · apply quiet_ext r.symm hl hn xy.2
    intro d k a
    rw [(read d k a).1.velocity m,(read d k a).2.velocity n,hy]


/-- For a common schedule, the germ and one return check per time are
equivalent to the complete survey. No other launch need be given a label. -/
theorem Refocus.Split.germ_iff (r : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ) (hv : Work G V)
    (hf : F x = 0) :
    observation F L = observation G L ↔
      SameGerm F G L L x ∧ ∀ t ∈ L, (hg.atTime t (x,0)).1 = x := by
  constructor
  · intro he
    refine ⟨Eventually.of_forall fun _ => by rw [he],fun t ht => ?_⟩
    rw [← (r.phase_iff hg ag.contDiff hv).mp he t ht,still r.complete r.regular hf]
  · rintro ⟨he,hr⟩
    apply (r.phase_iff hg ag.contDiff hv).mpr
    intro t ht
    funext z
    have a := r.germ_sampled hg af ag hv hf he hr (r.complete.run z) (hg.run z)
      (by rw [r.complete.start,hg.start]) (by rw [r.complete.start,hg.start]) ht
    exact Prod.ext a.1 a.2

theorem Refocus.Split.shared_germ (r : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ) (hv : Work G V)
    (hf : F x = 0) (hy : G x = 0) :
    SameGerm F G L L x ↔
      ∀ t ∈ closure (AddSubgroup.closure L : Set ℝ), r.complete.atTime t = hg.atTime t := by
  rw [← r.generated_iff hg ag.contDiff hv,r.germ_iff hg af ag hv hf]
  exact (and_iff_left fun t _ => by rw [still hg ag.contDiff hy]).symm

assert_kernel_only Refocus.Split.germ_sampled
assert_kernel_only Refocus.Split.germ_iff
assert_kernel_only Refocus.Split.shared_germ

end TetraStereo.Engine.RingSaddle.Passage
end
