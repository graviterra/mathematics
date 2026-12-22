import Mathlib.Data.Nat.Find
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Upward crossings give all subsequential limits between two recurrent endpoints. -/
open Filter Topology

namespace Gaussian.Cluster

/-- Large downward jumps are allowed. At an interior point, the first upward
crossing on a sufficiently late excursion has arbitrarily small overshoot. -/
theorem fill {r p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0))
    (step : ∀ n, r (n+1) ≤ r n + p n)
    (lo : ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, r n < ε)
    (hi : ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, 1 - ε < r n)
    (bound : ∀ n, r n ∈ Set.Icc (0:ℝ) 1)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (r ∘ u) atTop (𝓝 x) := by
  apply TopologicalSpace.FirstCountableTopology.tendsto_subseq
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε hε
  rw [frequently_atTop]
  intro m
  simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
  rcases hx.1.eq_or_lt with h0 | hx0
  · obtain ⟨n, hn, hn'⟩ := lo ε hε m
    exact ⟨n, hn, by constructor <;> linarith [(bound n).1]⟩
  rcases hx.2.eq_or_lt with h1 | hx1
  · obtain ⟨n, hn, hn'⟩ := hi ε hε m
    exact ⟨n, hn, by constructor <;> linarith [(bound n).2]⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually (gt_mem_nhds hε))
  obtain ⟨a, ha, ha'⟩ := lo x hx0 (max m N)
  have cross : ∃ n ≥ a, x < r n := by
    obtain ⟨b, hb, hb'⟩ := hi (1 - x) (sub_pos.mpr hx1) a
    exact ⟨b, hb, by linarith⟩
  obtain ⟨han, hn⟩ := Nat.find_spec cross
  have han' : a < Nat.find cross := han.lt_of_ne fun h => (ha'.trans_le (h ▸ hn.le)).false
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le a |>.trans_lt han'))
  have hak : a ≤ k := Nat.le_of_lt_succ (hk ▸ han')
  have hprev : r k ≤ x := le_of_not_gt fun h =>
    Nat.find_min cross (show k < Nat.find cross by omega) ⟨hak, h⟩
  have hsmall : p k < ε := hN k ((le_max_right m N).trans (ha.trans hak))
  rw [hk] at hn
  exact ⟨k+1, by omega, by constructor <;> linarith [step k]⟩

#print axioms fill

end Gaussian.Cluster
