import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rank of a restricted fixed space and entropy accumulation.
    The passage from signed flags to the per-grid estimates is a written proof. -/
namespace Graviterra.GridGrowth
open Module
noncomputable section

section
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
local notation "Space" => Submodule ℚ V
def dim (X : Space) := finrank ℚ X

/-- The i-th layer of the fixed space embeds into the part of the
i-th layer of the old flag above the same threshold of the new flag. -/
theorem slice (K E P Q R : Space) (k : K ≤ E) (q : Q ≤ P)
    (m : K ⊓ P ≤ R) :
    dim (K ⊓ P) - dim (K ⊓ Q) ≤ dim (E ⊓ R ⊓ P) - dim (E ⊓ R ⊓ Q) := by
  have h1 : (K ⊓ P) ⊔ (E ⊓ R ⊓ Q) ≤ E ⊓ R ⊓ P :=
    sup_le (le_inf (le_inf (inf_le_left.trans k) m) inf_le_right)
      (inf_le_inf_left _ q)
  have h2 : (K ⊓ P) ⊓ (E ⊓ R ⊓ Q) ≤ K ⊓ Q :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have a := Submodule.finrank_mono h1
  have b := Submodule.finrank_mono h2
  have c := Submodule.finrank_sup_add_finrank_inf_eq (K ⊓ P) (E ⊓ R ⊓ Q)
  unfold dim
  omega

theorem movement (n : ℕ) (K E : Space) (P R : ℕ → Space)
    (k : K ≤ E) (p : P 0 = ⊤) (z : P n = ⊥)
    (incl : ∀ i, P (i+1) ≤ P i) (move : ∀ i, K ⊓ P i ≤ R i) :
    dim K ≤ ∑ i ∈ Finset.range n, (dim (E ⊓ R i ⊓ P i) - dim (E ⊓ R i ⊓ P (i+1))) := by
  have aux (j : ℕ) : dim K ≤ dim (K ⊓ P j) +
      ∑ i ∈ Finset.range j, (dim (E ⊓ R i ⊓ P i) - dim (E ⊓ R i ⊓ P (i+1))) := by
    induction j with
    | zero => simp [p]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hs := slice K E (P j) (P (j+1)) (R j) k (incl j) (move j)
      omega
  have h := aux n
  rw [z, inf_bot_eq] at h
  simpa [dim] using h
end

/-- An integrated three-cell bound, with the median as origin. -/
theorem escape {M D T p : ℝ} (hM : 0 < M)
    (rank : M/16 ≤ (8*T+4*D)*4096^2 + M/64)
    (trunc : T ≤ M/2^34 + M*p) (low : D < M/2^33) :
    1/2^34 < p := by
  apply lt_of_mul_lt_mul_left _ hM.le
  linarith

/-- From the per-grid rank inequalities to a defect lower bound.
The smallest child width is r. H is the entropy budget in bits. -/
theorem finiteGrid {N : ℕ} (z : ℕ → ℝ) (w : ℕ → ℝ) (r D H : ℝ)
    (n : 0 < N) (budget : H*2^44 ≤ N) (rpos : 0 < r)
    (smallest : ∀ i < N, r ≤ w i) (hz : 0 ≤ z 0) (top : z N ≤ H)
    (rank : ∀ i < N, 1/2^38 ≤ 4*(z (i+1)-z i + 1/2^44) + 2*D/(9*(w i)^2)) :
    r^2/2^41 ≤ D := by
  by_contra! tiny
  have step (i : ℕ) (hi : i < N) : 1/2^44 < z (i+1) - z i := by
    have lo := smallest i hi
    have hw := lt_of_lt_of_le rpos lo
    have e : 2*D/(9*(w i)^2) < 1/2^41 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [sq_le_sq₀ rpos.le hw.le |>.mpr lo,sq_pos_of_pos rpos]
    linarith [rank i hi]
  have grow (j : ℕ) (hj : j < N) : ((j:ℝ)+1)/2^44 < z (j+1) := by
    induction j with
    | zero => simpa using lt_of_lt_of_le (step 0 hj) (sub_le_self _ hz)
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),step (j+1) hj]
  cases N with
  | zero => omega
  | succ N =>
    rw [Nat.cast_succ] at budget
    linarith [grow N (by omega)]

#print axioms movement
#print axioms escape
#print axioms finiteGrid
end
end Graviterra.GridGrowth
