import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Amplification for many cuts with one common midpoint. -/
noncomputable section
open Filter Topology
namespace Gaussian.Amplification

variable {L ι : Type*} [Lattice L] [OrderBot L]

theorem cover (d : L → ℝ) (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (H : L) (U : ι → L) (e : ℝ)
    (escape : ∀ i, d (U i) - d (H ⊓ U i) ≤ e) (s : Finset ι) :
    d (s.sup U) ≤ d H + s.card * e := by
  classical
  apply (mono (show s.sup U ≤ H ⊔ s.sup U from le_sup_right)).trans
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      sup_comm (U i), ← sup_assoc]
    have h := mono (show H ⊓ U i ≤ (H ⊔ s.sup U) ⊓ U i from inf_le_inf le_sup_left le_rfl)
    linarith [modular (H ⊔ s.sup U) (U i), escape i]

/-- q is the rank of the common upper cut, r is the sum of the
escape bounds and m is the expected number of classical hits. -/
theorem separation {q r m R B : ℕ → ℝ}
    (geo : ∀ n, R n ≤ q n + r n) (prob : ∀ n, 1 - B n ≤ 1 / m n)
    (nonneg : ∀ n, 0 ≤ R n) (mass : ∀ n, B n ≤ 1)
    (hq : Tendsto q atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => B n - R n) atTop (𝓝 1) := by
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hm) |>.sub (hq.add hr)
  rw [sub_zero, zero_add, sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    dsimp only
    linarith [geo n, prob n]
  · intro n
    dsimp only
    linarith [mass n, nonneg n]

#print axioms cover
#print axioms separation
end Gaussian.Amplification
