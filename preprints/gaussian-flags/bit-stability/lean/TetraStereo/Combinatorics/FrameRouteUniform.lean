import TetraStereo.Combinatorics.FrameRouteRows

/-! # A single set of almost full density suffices

The error estimate holds eventually for all routings agreeing on the
given set. The exceptional sets may have no relation from one stage
to the next. The convergence is ordinary before passage to the model.
-/
namespace Graviterra.FrameRoute.Rows
open Filter Topology Fintype BorrowedBit GridMetric SignedSelection RankForcing
  RankForcing.Table Replication FairBridge
noncomputable section
variable {J A : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  [∀ k, Fintype (A k)] {S : Rules} (h : Output S) (R : Rows J)
local notation "G" => realized S
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

theorem uniform (r : Sparse h) (K : ∀ k, Finset (A k))
    (dense : Tendsto (fun k => ((K k).card : ℝ) / card (A k)) atTop (𝓝 1))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (e : A k ≃ Bits (J k)) (p : Equiv.Perm (Bits (J k)))
      (f g : Equiv.Perm (A k)), (∀ a ∈ K k, f a = g a) →
        sq (G) (schedule h (R.u k) (routed e p f) (R.x k))
          (schedule h (R.u k) (routed e p g) (R.x k)) < ε := by
  obtain ⟨C,c,b⟩ := R.bound
  obtain ⟨δ,d,close⟩ := chart_uniform h r (show 0 < ε / (2*C) by positivity)
  have l := dense.const_sub (1:ℝ)
  rw [sub_self] at l
  filter_upwards [b,l.eventually (gt_mem_nhds d)] with k hk lk
  intro e p f g agree
  refine lt_of_le_of_lt (close (R.u k) _ _ (R.x k) (R.b k) (R.nonneg k)
    (fun i _ => (common_rate e p agree i).trans lk.le)) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk.2 (by positivity)) ?_
  rw [show C*(ε/(2*C)) = ε/2 by field_simp]
  exact half_lt_self he

theorem compare (r : Sparse h) (K : ∀ k, Finset (A k))
    (dense : Tendsto (fun k => ((K k).card : ℝ) / card (A k)) atTop (𝓝 1))
    (e : ∀ k, A k ≃ Bits (J k)) (p : ∀ k, Equiv.Perm (Bits (J k)))
    (f g : ∀ k, Equiv.Perm (A k)) (agree : ∀ k a, a ∈ K k → f k a = g k a) :
    Tendsto (fun k => sq (G) (schedule h (R.u k) (routed (e k) (p k) (f k)) (R.x k))
      (schedule h (R.u k) (routed (e k) (p k) (g k)) (R.x k))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [R.uniform h r K dense he] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (cost_nonneg _ _ _)]
  exact hk (e k) (p k) (f k) (g k) (agree k)

theorem equal (r : Sparse h) (K : ∀ k, Finset (A k))
    (dense : Tendsto (fun k => ((K k).card : ℝ) / card (A k)) atTop (𝓝 1))
    (e : ∀ k, A k ≃ Bits (J k)) (p : ∀ k, Equiv.Perm (Bits (J k)))
    (f g : ∀ k, Equiv.Perm (A k)) (agree : ∀ k a, a ∈ K k → f k a = g k a) :
    readout (R.sample h (fun k => routed (e k) (p k) (f k))) =
      readout (R.sample h (fun k => routed (e k) (p k) (g k))) :=
  (Passage.same_point _ _).mpr ((R.compare h r K dense e p f g agree).mono_left Passage.refines)

#print axioms uniform
#print axioms compare
#print axioms equal
end
end Graviterra.FrameRoute.Rows
