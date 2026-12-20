import TetraStereo.Combinatorics.RadixWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Energy bounds for signed block charts

The entropy clock gives a genuine limit for the bit count per symbol,
including the singleton alphabet. The common translation used to make
a chart nonnegative costs at most a factor four in the envelope.
-/
namespace Graviterra.FrameRoute
open Filter Topology Fintype
noncomputable section
variable (c : Radix.Clock)

theorem positive (k : ℕ) : 0 < (c.n k : ℝ) := by
  exact_mod_cast (Nat.zero_le k).trans_lt (c.grow k)

theorem width_rate (d : ℕ) (hd : 0 < d) :
    Tendsto (fun k => (c.width k d : ℝ) / c.n k) atTop (𝓝 (Radix.rate d)) := by
  have t : Tendsto (fun k => (c.n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := id) (fun k => (c.grow k).le) tendsto_id)
  have e := ((c.discrepancy d hd).div_atTop t).add_const (Radix.rate d)
  rw [zero_add] at e
  apply e.congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only
  have p := (positive c k).ne'
  field_simp
  ring

def envelope (M : ℝ) (k : ℕ) := M / Real.sqrt (c.n k)

variable {M : ℝ} {J : Type} [Fintype J] {k : ℕ} {x : J → ℝ}

theorem raw_energy (h : ∀ i, |x i| ≤ envelope c M k) :
    ∑ i, (x i)^2 ≤ M^2 * ((card J:ℝ) / c.n k) := by
  calc
    _ ≤ ∑ _ : J, (envelope c M k)^2 := Finset.sum_le_sum fun i _ =>
        (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,envelope,div_pow,
        Real.sq_sqrt (positive c k).le]
      ring

omit [Fintype J] in
theorem translated (h : ∀ i, |x i| ≤ envelope c M k) (i : J) :
    0 ≤ x i + envelope c M k ∧ |x i + envelope c M k| ≤ envelope c (2*M) k := by
  have a := abs_le.mp (h i)
  have z : 0 ≤ x i + envelope c M k := by linarith
  refine ⟨z,?_⟩
  rw [abs_of_nonneg z,show envelope c (2*M) k = 2*envelope c M k by unfold envelope; ring]
  linarith

theorem shifted_energy (h : ∀ i, |x i| ≤ envelope c M k) :
    ∑ i, (x i + envelope c M k)^2 ≤ 4*M^2 * ((card J:ℝ) / c.n k) := by
  rw [show 4*M^2 = (2*M)^2 by ring]
  exact raw_energy c (x := fun i => x i + envelope c M k)
    (fun i => (translated c h i).2)

#print axioms positive
#print axioms width_rate
#print axioms raw_energy
#print axioms translated
#print axioms shifted_energy
end
end Graviterra.FrameRoute
