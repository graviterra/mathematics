import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Ordinary limits of the doubling construction. Input bounds apply
per finite term, after increasing constants for any initial exceptions.
The abstract box operation can be in arbitrary matrix arities. -/
namespace Graviterra.RankLimit
open Filter Topology
noncomputable section

/-- For n = 2^k take e = 2^(-k/6), so e^3 = 1/sqrt n.
E bounds the squared flag distance. -/
theorem balance {e a b E err : ℝ} (pos : 0 < e)
    (control : E ≤ b * e^3) (cut : err ≤ a * e + E / e^2) :
    err ≤ (a+b) * e := by
  have h : E / e^2 ≤ b * e := by
    apply (div_le_iff₀ (by positivity : 0 < e^2)).mpr
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using control
  linarith

structure Diagram (T : Type*) where
  read : T → ℕ → ℝ
  rate : ℝ
  small : rate < 1
  K : T → ℝ
  step : ∀ t n, dist (read t n) (read t (n+1)) ≤ K t * rate^n

variable {T : Type*} (D : Diagram T)

theorem converges (t : T) : ∃ r, Tendsto (D.read t) atTop (𝓝 r) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric D.rate (D.K t) D.small (D.step t))

def rank (t : T) := (converges D t).choose

theorem limitRank (t : T) : Tendsto (D.read t) atTop (𝓝 (rank D t)) :=
  (converges D t).choose_spec

theorem error (t : T) (n : ℕ) :
    dist (D.read t n) (rank D t) ≤ D.K t * D.rate^n / (1-D.rate) :=
  dist_le_of_le_geometric_of_tendsto D.rate (D.K t) D.small (D.step t) (limitRank D t) n

/-- Alternative placements with vanishing discrepancies have the same limit. -/
theorem same {t : T} (y : ℕ → ℝ)
    (h : Tendsto (fun n => y n - D.read t n) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 (rank D t)) := by
  simpa using h.add (limitRank D t)

/-- Use disjoint placements to calculate the product. The chosen
placements for the three terms can be different. -/
theorem exactBox (a b c : T) (x y : ℕ → ℝ)
    (ha : Tendsto (fun n => x n - D.read a n) atTop (𝓝 0))
    (hb : Tendsto (fun n => y n - D.read b n) atTop (𝓝 0))
    (hc : Tendsto (fun n => x n * y n - D.read c n) atTop (𝓝 0)) :
    rank D c = rank D a * rank D b :=
  tendsto_nhds_unique (same D (fun n => x n * y n) hc)
    ((same D x ha).mul (same D y hb))

#print axioms balance
#print axioms converges
#print axioms error
#print axioms exactBox
end
end Graviterra.RankLimit
