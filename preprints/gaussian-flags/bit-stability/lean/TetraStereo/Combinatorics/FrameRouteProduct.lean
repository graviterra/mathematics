import TetraStereo.Combinatorics.FrameRouteUniform
import TetraStereo.Combinatorics.RadixFactors

/-! # Global and blockwise routes give the same point

Independent factor relabelings can change at every stage. The bit placement,
cube labelling, initial chart, and signed weights are arbitrary under a
single uniform coefficient bound. There are no spare or padding bits.
-/
namespace Graviterra.FrameRoute
open Filter Topology Fintype BorrowedBit GridMetric SignedSelection RankForcing
  RankForcing.Table Replication FairBridge
noncomputable section
variable (c : Radix.Clock) {ι : Type} [Fintype ι] [DecidableEq ι]
  (D : ι → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {S : Rules} (h : Output S)
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

/-- The type of all separate blocks has a cube labelling even for odd radices. -/
def productBits (k : ℕ) :
    c.Blocks D k ≃ Bits (Fin (c.width k (card (∀ i, D i)))) :=
  Fintype.equivOfCardEq (((c.product D).size k).trans (c.bits_card _ k).symm)

theorem width_forced (e : ∀ k, c.Blocks D k ≃ Bits (J k)) (k : ℕ) :
    card (J k) = c.width k (card (∀ i, D i)) := by
  have eq := (card_congr (e k).symm).trans ((c.product D).size k)
  simp only [Bits,card_fun,card_bool] at eq
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) eq

def weighted (e : ∀ k, c.Blocks D k ≃ Bits (J k))
    (u : ∀ k, J k ↪ ℕ) (x : ∀ k, J k → ℝ) {M : ℝ}
    (hx : ∀ k i, |x k i| ≤ envelope c M k) : Rows J :=
  Rows.ofClock c Fintype.card_pos (width_forced c D e) u x hx

theorem product_equal (r : Sparse h) (R : Rows J)
    (e : ∀ k, c.Blocks D k ≃ Bits (J k)) (p : ∀ k, Equiv.Perm (Bits (J k)))
    (g : ∀ _ : ℕ, ∀ i, Equiv.Perm (D i)) :
    readout (R.sample h (fun k => routed (e k) (p k) (c.globalMap D k (g k)))) =
      readout (R.sample h (fun k => routed (e k) (p k) (c.localMap D k (g k)))) :=
  R.equal h r (c.shared D) (c.shared_density D) e p
    (fun k => c.globalMap D k (g k)) (fun k => c.localMap D k (g k))
    (fun k a ha => c.together D k a ha (g k))

theorem weighted_product (r : Sparse h)
    (e : ∀ k, c.Blocks D k ≃ Bits (J k)) (p : ∀ k, Equiv.Perm (Bits (J k)))
    (g : ∀ _ : ℕ, ∀ i, Equiv.Perm (D i))
    (u : ∀ k, J k ↪ ℕ) (x : ∀ k, J k → ℝ) {M : ℝ}
    (hx : ∀ k i, |x k i| ≤ envelope c M k) :
    let R := weighted c D e u x hx
    readout (R.sample h (fun k => routed (e k) (p k) (c.globalMap D k (g k)))) =
      readout (R.sample h (fun k => routed (e k) (p k) (c.localMap D k (g k)))) :=
  product_equal c D h r (weighted c D e u x hx) e p g

#print axioms productBits
#print axioms width_forced
#print axioms weighted
#print axioms product_equal
#print axioms weighted_product
end
end Graviterra.FrameRoute
