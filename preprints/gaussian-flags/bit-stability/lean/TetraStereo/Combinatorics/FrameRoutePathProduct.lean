import TetraStereo.Combinatorics.FrameRoutePaths
import TetraStereo.Combinatorics.FrameRouteProduct

/-! # Transport of weighted equal-cell paths on finite product alphabets

A sequence of actual paths, together with its loss-time bound, produces
two local samples with equal readouts. The energy conclusion is independent
of the sparse comparison and holds for every sequence of routings.
-/
namespace Graviterra.FrameRoute
open Filter Topology Fintype GridMetric SignedSelection RankForcing
  RankForcing.Table Replication CubeAdapt
noncomputable section
variable {S : Rules} (h : Output S)
local notation "out" => Passage.universeOf h
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

namespace Paths
variable {A : ℕ → Type} [∀ k, Fintype (A k)] {m : ℕ → ℕ} (B : Paths A m)

theorem energy (g : ∀ k, Equiv.Perm (A k)) {t : ℝ}
    (limit : Tendsto (fun k => ∑ i : Fin (m k), (times (B.P k) i)^2) atTop (𝓝 t)) :
    sq (G) (readout (B.sample h g)) (origin (G)) = t := by
  apply (out).ordinaryDistance (.read (B.sample h g)) .zero
  apply limit.congr'
  refine Eventually.of_forall fun k => ?_
  change _ = sq (realized S)
    (schedule h (B.rows.u k) (routed (B.ref k) (B.base k) (g k)) (B.rows.x k))
    (origin (realized S))
  rw [schedule,mixed_energy,B.weights]

end Paths

variable (c : Radix.Clock) {ι : Type} [Fintype ι] [DecidableEq ι]
  (D : ι → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {m : ℕ → ℕ}

def weightedPaths (ref : ∀ k, c.Blocks D k ≃ Word (m k)) (u : ∀ k, Fin (m k) ↪ ℕ)
    {P : ∀ k, ℝ → Setoid (c.Blocks D k)} (p : ∀ k, Path (P k)) {M : ℝ}
    (bound : ∀ k (i : Fin (m k)), |times (P k) i| ≤ envelope c M k) :
    Paths (c.Blocks D) m where
  ref := ref
  P := P
  path := p
  rows := weighted c D ref u (fun k => times (P k)) bound
  weights _ := rfl

theorem path_product (r : FairBridge.Sparse h)
    (ref : ∀ k, c.Blocks D k ≃ Word (m k)) (u : ∀ k, Fin (m k) ↪ ℕ)
    {P : ∀ k, ℝ → Setoid (c.Blocks D k)} (p : ∀ k, Path (P k)) {M : ℝ}
    (bound : ∀ k (i : Fin (m k)), |times (P k) i| ≤ envelope c M k)
    (g : ∀ _ : ℕ, ∀ i, Equiv.Perm (D i)) :
    let B := weightedPaths c D ref u p bound
    readout (B.sample h (fun k => c.globalMap D k (g k))) =
      readout (B.sample h (fun k => c.localMap D k (g k))) :=
  (weightedPaths c D ref u p bound).same h r (c.shared D) (c.shared_density D) _ _
    (fun k a ha => c.together D k a ha (g k))

#print axioms Paths.energy
#print axioms weightedPaths
#print axioms path_product
end
end Graviterra.FrameRoute
