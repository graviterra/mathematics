import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCloud
import Mathlib.Order.Interval.Set.Infinite

/-!
# A projected cloud either has finitely many values or fills an interval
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


omit [FiniteDimensional ℝ X] in
theorem no_interval_locally {S : Set ℝ} (hn : ¬ ∃ a b : ℝ, a < b ∧ Icc a b ⊆ S)
    {g : X → ℝ} (hg : Continuous g) (im : ∀ᶠ a in 𝓝 p, g a ∈ S) :
    ∀ᶠ a in 𝓝 p, g a = g p := by
  obtain ⟨r,hr,hg'⟩ := Metric.eventually_nhds_iff.mp im
  have he : g '' Metric.ball p r ⊆ S := by
    rintro _ ⟨a,ha,rfl⟩
    exact hg' ha
  have ht := (convex_ball p r).isPreconnected
  have hp := Metric.mem_ball_self (x := p) hr
  filter_upwards [Metric.ball_mem_nhds p hr] with a ha
  rcases lt_trichotomy (g a) (g p) with h|h|h
  · exact (hn ⟨_,_,h,(ht.intermediate_value ha hp hg.continuousOn).trans he⟩).elim
  · exact h
  · exact (hn ⟨_,_,h,(ht.intermediate_value hp ha hg.continuousOn).trans he⟩).elim

/-- Every direction outside the exact force ambiguity gives a genuine
interval of scalar readings, already at one unlabelled budget slice. -/
theorem cloud_interval (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (x : X) (hb : 0 < B) :
    d ∉ missed F L ↔ ∃ a b : ℝ, a < b ∧ Icc a b ⊆ readings d (cloud F L x B) := by
  constructor
  · intro hne
    by_contra hi
    rw [r.missed_eq] at hne
    obtain ⟨_,_,_,o,g⟩ := r.tail
    apply hne
    apply cloud_quiet g o r.complete ha (x := x)
    intro t ht
    have hc := r.complete.at_continuous r.regular t
    have hq : Continuous (fun a => ⟪d,(r.complete.atTime t (x,a)).1⟫_ℝ) :=
      continuous_const.inner ((hc.comp (continuous_const.prodMk continuous_id)).fst)
    exact ⟨0,_,no_interval_locally hi hq ((slow_zero hb).mono fun a he =>
      ⟨_,cloud.contains r.complete ht he,rfl⟩)⟩
  · rintro ⟨a,b,hab,hs⟩ hm
    rw [one_cloud r ha hl hn x hb] at hm
    exact Set.Icc_infinite hab ((show (readings d (cloud F L x B)).Finite from hm).subset hs)

assert_kernel_only no_interval_locally
assert_kernel_only cloud_interval

end TetraStereo.Engine.RingSaddle.Passage
end
