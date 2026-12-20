import TetraStereo.Combinatorics.FrameRouteEnergy
import TetraStereo.Combinatorics.FrameRouteCommon
import TetraStereo.Combinatorics.PassageAll

/-! # Weighted charts as points of the universal passage space

A uniform bound on the original and translated energies suffices.
No chart coherence or fixed choice of positions is required.
-/
namespace Graviterra.FrameRoute
open Filter Topology Fintype BorrowedBit GridMetric SignedSelection RankForcing
  RankForcing.Table Replication
noncomputable section
variable {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {S : Rules} (h : Output S)
local notation "G" => realized S

structure Rows (J : ℕ → Type) [∀ k, Fintype (J k)] where
  u : ∀ k, J k ↪ ℕ
  x : ∀ k, J k → ℝ
  b : ℕ → ℝ
  nonneg : ∀ k i, 0 ≤ x k i + b k
  bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, (∑ i, (x k i)^2) ≤ C ∧
    (∑ i, (x k i + b k)^2) ≤ C

namespace Rows

omit [∀ k, DecidableEq (J k)] in
theorem clock_bound (c : Radix.Clock) {d : ℕ} (hd : 0 < d)
    (w : ∀ k, card (J k) = c.width k d) {M : ℝ} {x : ∀ k, J k → ℝ}
    (hx : ∀ k i, |x k i| ≤ envelope c M k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, (∑ i, (x k i)^2) ≤ C ∧
      (∑ i, (x k i + envelope c M k)^2) ≤ C := by
  have p := Radix.rate_nonneg hd
  refine ⟨4*M^2 * (Radix.rate d + 1) + 1, by positivity, ?_⟩
  filter_upwards [(width_rate c d hd).eventually (gt_mem_nhds (lt_add_one _))] with k hk
  have e : (card (J k):ℝ) / c.n k ≤ Radix.rate d + 1 := by rw [w]; exact hk.le
  constructor
  · refine (raw_energy c (hx k)).trans ?_
    have z := mul_le_mul_of_nonneg_left e (sq_nonneg M)
    have v := mul_nonneg (sq_nonneg M) (show 0 ≤ Radix.rate d + 1 by positivity)
    linarith only [z,v]
  refine (shifted_energy c (hx k)).trans ?_
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

def ofClock (c : Radix.Clock) {d : ℕ} (hd : 0 < d)
    (w : ∀ k, card (J k) = c.width k d) (u : ∀ k, J k ↪ ℕ)
    (x : ∀ k, J k → ℝ) {M : ℝ} (hx : ∀ k i, |x k i| ≤ envelope c M k) : Rows J where
  u := u
  x := x
  b := envelope c M
  nonneg k i := (translated c (hx k) i).1
  bound := clock_bound c hd w hx

variable (R : Rows J)

def sample (p : ∀ k, Equiv.Perm (Bits (J k))) : Passage.Sample h where
  atStage k := schedule h (R.u k) (p k) (R.x k)
  member k := ((linear_generated h (R.u k) Finset.univ.toList (R.x k)).relabel
    (lifted (R.u k) (p k))).mem_hull
  bounded := by
    obtain ⟨C,_,b⟩ := R.bound
    refine ⟨Real.sqrt C,?_⟩
    apply Eventually.filter_mono Passage.refines
    filter_upwards [b] with k hk
    unfold radius schedule
    rw [mixed_energy]
    exact Real.sqrt_le_sqrt hk.1

#print axioms clock_bound
#print axioms ofClock
#print axioms sample
end Rows
end
end Graviterra.FrameRoute
