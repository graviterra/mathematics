import TetraStereo.Gaussian.HatArithmeticSlope
import TetraStereo.Gaussian.HatArithmeticRecovery

/-!
# Graviterra — a multiplicative section of the truncated scalar valuation

For every real r ≥ 0 choose a single scalar of rank max(0,1-r) so that
multiplication adds exponents exactly. The entire ray from one onward
goes to zero. The choices work simultaneously at every depth sequence
and every free ultrafilter.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Grid

open Filter
open scoped Topology

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

def monomial (S : System) [Module ℚ (Space S)] (N : ℕ → ℕ) (r : ℝ) : Center S :=
  integers S (digits (exponent r ∘ N))

theorem monomial_zero : monomial S N 0 = 1 := by
  have e : digits (exponent 0 ∘ N) = 1 := by
    funext n
    simp [digits,exponent_zero]
  rw [monomial,e,map_one]

include d hn

theorem agree {a b : ℕ → ℤ} (h : ∀ᶠ n in along S, a n = b n) :
    integers S a = integers S b := by
  apply sub_eq_zero.mp
  rw [← map_sub,← (valuation d hn).zero]
  change value (scalarSeq S (a-b)) = 1
  apply at_depth d
  filter_upwards [h] with i hi
  rw [Pi.sub_apply,hi,sub_self]
  exact dvd_zero _

theorem monomial_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    monomial S N (r+s) = monomial S N r * monomial S N s := by
  unfold monomial
  rw [← map_mul,← digits_add]
  apply agree d hn
  filter_upwards [hn.eventually (exponent_add hr hs)] with i hi
  simp only [digits,Function.comp_apply,Pi.add_apply,hi]

theorem monomial_value {r : ℝ} (hr : 0 ≤ r) :
    (valuation d hn).v (monomial S N r) = min 1 r := by
  change value (scalarSeq S (digits (exponent r ∘ N))) = _
  apply tendsto_nhds_unique (scalar_value_limit d _)
  have ht := (tendsto_const_nhds (x := (1:ℝ))).min ((exponent_limit hr).comp hn)
  apply ht.congr
  intro i
  simp only [truncated,digits,Function.comp_apply,Nat.cast_pow,Nat.cast_ofNat,bits_power,
    Nat.cast_min]
  conv_lhs => lhs; rw [← div_self (Nat.cast_ne_zero.mpr (d.pos i).ne' : (N i:ℝ) ≠ 0)]
  exact min_div_div_right (Nat.cast_nonneg _) _ _

theorem monomial_vanishes {r : ℝ} (hr : 0 ≤ r) :
    monomial S N r = 0 ↔ 1 ≤ r := by
  rw [← (valuation d hn).zero,monomial_value d hn hr,min_eq_left_iff]

theorem generates (x : Center S) :
    let p := monomial S N ((valuation d hn).v x)
    p ∣ x ∧ x ∣ p := by
  have h := ((monomial_value d hn ((valuation d hn).bounds x).1).trans
    (min_eq_right ((valuation d hn).bounds x).2))
  exact ⟨detect d hn _ _ h.le,detect d hn _ _ h.ge⟩

omit d hn in
theorem gaussian_monomials (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    ∃ t : ℝ → Center G, t 0 = 1 ∧
      (∀ r s, 0 ≤ r → 0 ≤ s → t (r+s) = t r * t s) ∧
      (∀ r, 0 ≤ r → 1 - imageRank (t r).val = min 1 r) ∧
      ∀ x : Center G,
        let p := t (1 - imageRank x.val)
        p ∣ x ∧ x ∣ p := by
  let G := Shear.gaussian I u hu
  letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  have d := gaussian_dyadic I u hu
  have h := depth_diverges I u hu
  exact ⟨monomial G Shear.depth,monomial_zero,fun _ _ => monomial_add d h,
    fun _ => monomial_value d h,generates d h⟩

#print axioms monomial_add
#print axioms monomial_value
#print axioms monomial_vanishes
#print axioms generates
#print axioms gaussian_monomials

end Graviterra.Hat.Arithmetic.Grid
