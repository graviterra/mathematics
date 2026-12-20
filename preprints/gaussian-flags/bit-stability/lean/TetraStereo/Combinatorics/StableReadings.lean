import TetraStereo.Combinatorics.SwitchingAutomatic
import TetraStereo.Combinatorics.FairBridgeMean
import TetraStereo.Combinatorics.FrameRoutePathProduct
import TetraStereo.Combinatorics.RadixSix

/-! # From a signed table to coding stability, with no continuity input -/
namespace Graviterra.StableReadings
open SignedOrbit SignedSelection GridMetric BorrowedBit RankForcing RankForcing.Table
  Replication FrameRoute Filter Topology
noncomputable section
variable {S : Rules} (h : Output S)
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

theorem fourth {s : Finset ℕ} {f g : Cube s → Bool} {l m : Label}
    (a : FairBridge.Reads l f) (b : FairBridge.Reads m g) :
    FairBridge.dist h l m ^ 4 ≤ 2^21 * FairBridge.rate f g := by
  norm_num
  exact FairBridge.holder_fourth h (Switching.selector h) a b

variable {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]

theorem vanishing (R : Rows J) (p q : ∀ k, Equiv.Perm (Bits (J k)))
    (v : Tendsto (FairBridge.error R p q) atTop (𝓝 0)) :
    readout (R.sample h p) = readout (R.sample h q) :=
  FairBridge.mean_equal h R p q (Switching.selector h) v

variable (c : Radix.Clock) {ι : Type} [Fintype ι] [DecidableEq ι]
  (D : ι → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

theorem products (R : Rows J) (e : ∀ k, c.Blocks D k ≃ Bits (J k))
    (p : ∀ k, Equiv.Perm (Bits (J k))) (g : ∀ _ : ℕ, ∀ i, Equiv.Perm (D i)) :
    readout (R.sample h (fun k => routed (e k) (p k) (c.globalMap D k (g k)))) =
    readout (R.sample h (fun k => routed (e k) (p k) (c.localMap D k (g k)))) :=
  product_equal c D h (Switching.automatic h) R e p g

open Radix.Clock in
theorem six (R : Rows J) (e : ∀ k, c.Blocks Radix.Clock.six k ≃ Bits (J k))
    (p : ∀ k, Equiv.Perm (Bits (J k))) :
    (∀ k, c.globalMap Radix.Clock.six k flip ≠ c.localMap Radix.Clock.six k flip) ∧
    readout (R.sample h (fun k => routed (e k) (p k) (c.globalMap Radix.Clock.six k flip))) =
    readout (R.sample h (fun k => routed (e k) (p k) (c.localMap Radix.Clock.six k flip))) :=
  ⟨c.six_limit.1,products h c Radix.Clock.six R e p (fun _ => flip)⟩

open CubeAdapt in
theorem paths {m : ℕ → ℕ} (ref : ∀ k, c.Blocks D k ≃ Word (m k)) (u : ∀ k, Fin (m k) ↪ ℕ)
    {P : ∀ k, ℝ → Setoid (c.Blocks D k)} (p : ∀ k, Path (P k)) {M : ℝ}
    (bound : ∀ k (i : Fin (m k)), |times (P k) i| ≤ envelope c M k)
    (g : ∀ _ : ℕ, ∀ i, Equiv.Perm (D i)) :
    let B := weightedPaths c D ref u p bound
    readout (B.sample h (fun k => c.globalMap D k (g k))) =
      readout (B.sample h (fun k => c.localMap D k (g k))) :=
  path_product h c D (Switching.automatic h) ref u p bound g

#print axioms fourth
#print axioms vanishing
#print axioms products
#print axioms six
#print axioms paths
end
end Graviterra.StableReadings
