import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteSum

/-!
# Every positive lag identifies the total force in smooth positive-rest-length networks
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {x y : X} {σ : ℝ}

variable {F G : X → X} {U V : X → ℝ} {h : ℝ} {L M : Set ℝ}

theorem Bond.restoring (e : Bond X Y) : Restoring e.force e.energy := by
  refine ⟨e.work,e.regular,e.linear,_,e.offset,?_⟩
  filter_upwards [eventually_ge_atTop (‖e.J.adjoint‖ / e.rest)] with σ hs
  exact ⟨_,e.detects hs⟩

theorem Restoring.identify (r : Restoring F U) (hv : Work G V)
    (hh : 0 < h) (hl : h ∈ closure L) (e : observation F L = observation G M) :
    F = G ∧ ∀ x y, U y - U x = V y - V x := by
  obtain ⟨A,b,o,hd⟩ := r.tail
  obtain ⟨σ,K,g⟩ := hd.exists
  have he := g.recovers o r.regular r.work hv hl hh e
  refine ⟨he,fun x y => ?_⟩
  have eq : (U-V) y = (U-V) x := by
    refine is_const_of_fderiv_eq_zero (r.work.diff.sub hv.diff) (fun z => ?_) y x
    rw [((r.work.minus hv) z).fderiv,he,sub_self]
    simp
  simp only [Pi.sub_apply] at eq
  linarith only [eq]

variable {ι : Type} (s : Finset ι) (e : ι → Bond X Y)

theorem network : Restoring (∑ i ∈ s, (e i).force) (∑ i ∈ s, (e i).energy) :=
  Restoring.sum s fun i => (e i).restoring

/-- The edges may be arranged in any topology. The competing force
need only be a gradient. Neither survey has to label the elapsed time. -/
theorem network_identification (hv : Work G V) (hh : 0 < h) (hl : h ∈ closure L)
    (eq : observation (∑ i ∈ s, (e i).force) L = observation G M) :
    Complete (∑ i ∈ s, (e i).force) ∧ (∑ i ∈ s, (e i).force) = G ∧
      ∀ x y, (∑ i ∈ s, (e i).energy) y - (∑ i ∈ s, (e i).energy) x = V y - V x :=
  ⟨(network s e).complete,(network s e).identify hv hh hl eq⟩

/-- In the same class, the exact support for any fixed nonempty
positive schedule is equivalent to the entire deterministic motion law. -/
theorem network_iff (hv : Work G V) (hh : 0 < h) (hl : h ∈ closure L) :
    observation (∑ i ∈ s, (e i).force) L = observation G L ↔
      ∀ q v, Motion (∑ i ∈ s, (e i).force) q v ↔ Motion G q v := by
  constructor
  · intro eq q v
    rw [(network_identification s e hv hh hl eq).2.1]
  · intro eq
    unfold observation travel
    simp_rw [eq]

assert_kernel_only Bond.restoring
assert_kernel_only Restoring.identify
assert_kernel_only network
assert_kernel_only network_identification
assert_kernel_only network_iff

end TetraStereo.Engine.RingSaddle.Passage
end
