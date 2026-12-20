import TetraStereo.Combinatorics.FairBridgeWeighted
import TetraStereo.Combinatorics.FrameRouteRows

/-! # Convergence of arbitrary routings from weighted mismatch

The two permutations can disagree at every state. The test concerns
their bit answers, with each bit weighted by its translated energy.
-/
namespace Graviterra.FairBridge
open Filter Topology Fintype BorrowedBit GridMetric SignedSelection RankForcing
  RankForcing.Table Replication FrameRoute
noncomputable section
variable {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {S : Rules} (h : Output S) (R : Rows J) (p q : ∀ k, Equiv.Perm (Bits (J k)))
local notation "G" => realized S
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

def error (k : ℕ) :=
  ∑ i, (R.x k i + R.b k)^2 * rate (answer (p k) i) (answer (q k) i)

theorem mean_limit (sel : SharpSelectorCost h) (vanish : Tendsto (error R p q) atTop (𝓝 0)) :
    Tendsto (fun k => sq (G) (schedule h (R.u k) (p k) (R.x k))
      (schedule h (R.u k) (q k) (R.x k))) atTop (𝓝 0) := by
  obtain ⟨C,_,b⟩ := R.bound
  have t := ((vanish.const_mul 2).const_mul C).sqrt.const_mul 1024
  simp only [mul_zero,Real.sqrt_zero] at t
  refine squeeze_zero' (Eventually.of_forall (fun _ => cost_nonneg _ _ _)) ?_ t
  filter_upwards [b] with k hk
  apply (schedule_weighted h (R.u k) sel (p k) (q k) (R.x k) (R.b k) (R.nonneg k)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  have eq : 2 * error R p q k =
      ∑ i, (R.x k i + R.b k)^2 * (2 * rate (answer (p k) i) (answer (q k) i)) := by
    rw [error,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [eq]
  exact mul_le_mul_of_nonneg_right hk.2 (Finset.sum_nonneg fun i _ => by unfold rate;positivity)

theorem mean_equal (sel : SharpSelectorCost h) (vanish : Tendsto (error R p q) atTop (𝓝 0)) :
    readout (R.sample h p) = readout (R.sample h q) :=
  (Passage.same_point _ _).mpr ((mean_limit h R p q sel vanish).mono_left Passage.refines)

#print axioms mean_limit
#print axioms mean_equal
end
end Graviterra.FairBridge
