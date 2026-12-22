import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassFlow
import TetraStereo.Engine.RingRotorPassLocal
import Mathlib.Analysis.Normed.Module.Basic

/-!
# One slow connection suffices at an accumulation time
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


variable {B a : ℝ}

/-- Any open set of tied directions determines the whole vector. -/
theorem open_directions {u f g : X}
    (he : ∀ᶠ z in 𝓝 u, ⟪f,z⟫_ℝ = ⟪g,z⟫_ℝ) : f = g := by
  let K := LinearMap.ker ((innerSL ℝ f - innerSL ℝ g).toLinearMap)
  have hk : (K : Set X) ∈ 𝓝 u := by
    filter_upwards [he] with z hz
    show ⟪f,z⟫_ℝ - ⟪g,z⟫_ℝ = 0
    exact sub_eq_zero.mpr hz
  have ht : K = ⊤ := K.eq_top_of_nonempty_interior' ⟨u,mem_interior_iff_mem_nhds.mpr hk⟩
  refine ext_inner_right ℝ fun z => sub_eq_zero.mp ?_
  have hz : z ∈ K := by rw [ht]; trivial
  exact hz

/-- No upper bound on the flight speed between the measured endpoints.
Only the launch and the arrival of one witness trajectory must be slow. -/
theorem one_slow [FiniteDimensional ℝ X] (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hf : Work F U) (hg : Work G V) (he : capped F L B = capped G M B)
    (ha : ∃ᶠ t in 𝓝[≠] a, t ∈ L) (h : Motion F q v)
    (h₁ : kinetic (v 0) < B) (h₂ : kinetic (v a) < B) :
    F (q 0) = G (q 0) := by
  have hk : Continuous (kinetic : X → ℝ) := by unfold kinetic; fun_prop
  have hu : Continuous (fun z => kinetic (hc.flow (q 0,z) a).2) :=
    hk.comp ((hc.continuous hd).snd.comp
      (show Continuous (fun z : X => (a,q 0,z)) by fun_prop))
  have h₂' : kinetic (hc.flow (q 0,v 0) a).2 < B := by rw [hc.actual hd h]; exact h₂
  apply open_directions (u := v 0)
  filter_upwards [hk.continuousAt.eventually (gt_mem_nhds h₁),
    hu.continuousAt.eventually (gt_mem_nhds h₂')] with z hz hz'
  have e := (hc.run (q 0,z)).initial hf hg he ha (by rw [hc.start]; exact hz) hz'
  simpa only [hc.start] using e

/-- Above any lower energy reference, every shape below that reference
plus the budget is visible. Completeness and the work identity suffice. -/
theorem sublevel (hc : Complete F) (hf : Work F U) (hg : Work G V)
    (he : capped F L B = capped G M B) (ha : ∃ᶠ t in 𝓝[≠] a, t ∈ L)
    {m : ℝ} (hm : ∀ z, m ≤ U z) (hx : U x < m + B) : F x = G x := by
  have h : ∀ᶠ u in 𝓝 (0:X), kinetic u + U x < m+B := by
    have h' : Continuous (fun u : X => kinetic u + U x) := by unfold kinetic; fun_prop
    exact h'.continuousAt.eventually (gt_mem_nhds (by simpa [kinetic] using hx))
  apply open_directions
  filter_upwards [h] with z hz
  obtain ⟨q,v,hq,hv,run⟩ := hc x z
  have e := run.energy hf 0 a
  rw [hq,hv] at e
  have h₁ : kinetic (v 0) < B := by rw [hv]; linarith only [hm x,hz]
  have h₂ : kinetic (v a) < B := by linarith only [hm (q a),hz,e]
  simpa only [hq,hv] using run.initial hf hg he ha h₁ h₂

theorem short_times (hc : Complete F) (hf : Work F U) (hg : Work G V)
    (he : capped F L B = capped G M B) (ha : ∃ᶠ t in 𝓝[≠] (0:ℝ), t ∈ L)
    (hb : 0 < B) : F = G := by
  funext x
  have h : ∀ᶠ u in 𝓝 (0:X), kinetic u < B := by
    have h' : Continuous (kinetic : X → ℝ) := by unfold kinetic; fun_prop
    exact h'.continuousAt.eventually (gt_mem_nhds (by simpa [kinetic] using hb))
  apply open_directions
  filter_upwards [h] with z hz
  obtain ⟨q,v,hq,hv,run⟩ := hc x z
  have h₁ : kinetic (v 0) < B := by rw [hv]; exact hz
  simpa only [hq,hv] using run.initial hf hg he ha h₁ h₁


assert_kernel_only open_directions
assert_kernel_only one_slow
assert_kernel_only sublevel
assert_kernel_only short_times

end TetraStereo.Engine.RingSaddle.Passage
end
