import TetraStereo.Combinatorics.PositiveCost
import TetraStereo.Combinatorics.FairBridgeWire

/-! # Signed schedules on a cube with two numberings

A single translation turns every coefficient nonnegative. Its cost is
measured by the energy of the translated schedule, not by the original
number of terms. Only the nonconstant part needs a bit comparison.
-/
namespace Graviterra.GridMetric
open SignedOrbit SignedSelection RankForcing RankForcing.Table Replication
  FairBridge BorrowedBit
noncomputable section
variable {S : Rules} (h : Output S) {ι : Type} [Fintype ι] [DecidableEq ι]
  (u : ι ↪ ℕ)
local notation "G" => realized S

def schedule (p : Equiv.Perm (Bits ι)) (x : ι → ℝ) := mixed h u (lifted u p) x

lemma chart_eq (p : Equiv.Perm (Bits ι)) (x : ι → ℝ) :
    schedule h u p x = onCube h u p ((standardFlat h u).read x) := by
  rw [onCube,show permutation p = p from Equiv.ext (permutation_apply p.bijective)]
  rfl

theorem chart_shift (p q : Equiv.Perm (Bits ι)) (x y : ι → ℝ) (b : ℝ) :
    sq (G) (schedule h u p (x + fun _ => b)) (schedule h u q (y + fun _ => b)) =
    sq (G) (schedule h u p x) (schedule h u q y) := by
  simp only [chart_eq]
  exact (family h u).shift calibrated_half p q x y b

theorem chart_estimate (p q : Equiv.Perm (Bits ι)) (x : ι → ℝ) (b : ℝ)
    (hx : ∀ i, 0 ≤ x i + b) {δ : ℝ}
    (small : ∀ i, x i + b ≠ 0 → sq (G) (wire h (lifted u p) (u i) true)
      (wire h (lifted u q) (u i) true) ≤ δ) :
    sq (G) (schedule h u p x) (schedule h u q x) ≤ (∑ i, (x i + b)^2) * δ := by
  rw [← chart_shift h u p q x x b]
  exact equal_cost h u u _ _ (x + fun _ => b) hx small

theorem chart_quantitative (r : SparseBounds h) {k : ℕ} (hk : 0 < k)
    (p q : Equiv.Perm (Bits ι)) (x : ι → ℝ) (b : ℝ)
    (hx : ∀ i, 0 ≤ x i + b)
    (small : ∀ i, x i + b ≠ 0 → rate (answer p i) (answer q i) ≤ 2/(16:ℝ)^k) :
    sq (G) (schedule h u p x) (schedule h u q x) ≤ (∑ i, (x i + b)^2) * (1024/(2:ℝ)^k) := by
  apply chart_estimate h u p q x b hx
  intro i hi
  rw [le_div_iff₀ (by positivity),mul_comm]
  have : ‹DecidableEq ι› = Classical.typeDecidableEq ι := Subsingleton.elim _ _
  subst_vars
  exact wire_bound u h hk r p q i i (small i hi)

theorem chart_uniform (r : Sparse h) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {J : Type} [Fintype J] [DecidableEq J] (v : J ↪ ℕ)
      (p q : Equiv.Perm (Bits J)) (x : J → ℝ) (b : ℝ),
      (∀ i, 0 ≤ x i + b) →
      (∀ i, x i + b ≠ 0 → rate (answer p i) (answer q i) ≤ δ) →
      sq (G) (schedule h v p x) (schedule h v q x) ≤ (∑ i, (x i + b)^2) * ε := by
  obtain ⟨δ,d,close⟩ := modulus h r (Real.sqrt_pos.mpr he)
  refine ⟨δ,d,?_⟩
  intro J _ _ v p q x b hx small
  apply chart_estimate h v p q x b hx
  intro i hi
  have z := close (wire_reads v p i) (wire_reads v q i)
    ((rate_pull _ _ (FairBridge.chart v)).le.trans (small i hi))
  exact (Real.sqrt_lt_sqrt_iff (cost_nonneg _ _ _)).mp z |>.le

#print axioms chart_shift
#print axioms chart_estimate
#print axioms chart_quantitative
#print axioms chart_uniform
end
end Graviterra.GridMetric
