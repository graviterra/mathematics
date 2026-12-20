import TetraStereo.HollowRestart
import Mathlib.Algebra.Order.Field.Basic

/-!
# Scalar factors in the hollow projection argument

The geometric input is a fibre estimate with multiplier W (W / δ)^r.
Here W is the normalized volume of the base, δ the minimum normalized
volume of a facet cone, and r the dimension of the fibre.
-/

namespace Hollow

/-- Both the scalar bound and its strict version away from the threshold. -/
def Transfer (u U W δ : ℚ) (n r : ℕ) : Prop :=
  W * (W / δ) ^ r ≤ U ^ (r+1) / u ^ (n+r+1) ∧
  (W ≠ U / u ^ (n+1) → W * (W / δ) ^ r < U ^ (r+1) / u ^ (n+r+1))

/-- Convert a geometric fibre bound into the two scaled mass comparisons
used in the restart. The fibre volume F must be positive for strictness. -/
theorem Transfer.scaled {u U W δ B F : ℚ} {n r : ℕ} (h : Transfer u U W δ n r)
    (hu : 0 < u) (hF : 0 < F) (hB : B ≤ W * (W / δ) ^ r * F) :
    u^(n+r+1) * B ≤ U^(r+1) * F ∧
    (u^(n+1) * W ≠ U → u^(n+r+1) * B < U^(r+1) * F) := by
  have hd := pow_pos hu (n+r+1)
  have he : u^(n+r+1) * (U^(r+1) / u^(n+r+1) * F) = U^(r+1) * F := by
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne']
  constructor
  · exact (mul_le_mul_of_nonneg_left (hB.trans (mul_le_mul_of_nonneg_right h.1 hF.le))
      hd.le).trans_eq he
  intro ne
  have hne : W ≠ U / u ^ (n+1) := by
    intro eq
    exact ne (by rw [eq, mul_div_cancel₀ _ (pow_pos hu (n+1)).ne'])
  exact (mul_lt_mul_of_pos_left (hB.trans_lt (mul_lt_mul_of_pos_right (h.2 hne) hF))
    hd).trans_eq he

private theorem transfer_identity (u U : ℚ) (n r : ℕ) :
    U / u ^ (n+1) * (U / u) ^ r = U ^ (r+1) / u ^ (n+r+1) := by
  rw [div_pow, div_mul_div_comm, ← pow_succ', ← pow_add, show n+1+r = n+r+1 by omega]

/-- The determinant lower bound on the facet cones suffices at any rank. -/
theorem wide_transfer {u U W δ : ℚ} {n : ℕ} (hu : 0 < u) (hw : 0 < W)
    (hW : W ≤ U / u ^ (n+1)) (hδ : 1 / u ^ n ≤ δ) (r : ℕ) :
    Transfer u U W δ n r := by
  have hd := div_pos (show (0:ℚ) < 1 from zero_lt_one) (pow_pos hu n)
  have hratio : W / δ ≤ U / u := calc
    W / δ ≤ (U / u ^ (n+1)) / (1 / u ^ n) :=
      div_le_div₀ (hw.le.trans hW) hW hd hδ
    _ = U / u := by
      rw [div_div_div_comm, div_one, pow_succ, mul_div_cancel_left₀ _ (pow_pos hu n).ne']
  have hp := pow_pos (div_pos hw (hd.trans_le hδ)) r
  have hb := pow_le_pow_left₀ (div_pos hw (hd.trans_le hδ)).le hratio r
  have hlast := mul_le_mul_of_nonneg_left hb (hw.le.trans hW)
  unfold Transfer
  rw [← transfer_identity]
  exact ⟨(mul_le_mul_of_nonneg_right hW hp.le).trans hlast,
    fun ne => (mul_lt_mul_of_pos_right (lt_of_le_of_ne hW ne) hp).trans_le hlast⟩

/-- The narrow interval admits a sharp estimate already for a one-dimensional
fibre. The two nonnegative summands vanish only when p = 1/u and q = 1. -/
theorem narrow_base {u p q : ℚ} (hu : 1 ≤ u) (hp : 1 / u ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) :
    (p+q) * ((p+q) / p) ≤ (u+1) ^ 2 / u ∧
    ((p+q) * ((p+q) / p) = (u+1) ^ 2 / u → p = 1 / u ∧ q = 1) := by
  have u0 : 0 < u := zero_lt_one.trans_le hu
  have p0 := (div_pos zero_lt_one u0).trans_le hp
  have pu := (div_le_iff₀ u0).mp hp
  have gap : (u+1)^2 * p - (p+q)*(p+q)*u =
      (p*u-1)*(u-p) + u*(1-q)*(2*p+1+q) := by ring
  have hfirst := mul_nonneg (sub_nonneg.mpr pu) (sub_nonneg.mpr ((hpq.trans hq).trans hu))
  have hlast : 0 < 2*p+1+q := by linarith
  have hsecond := mul_nonneg (mul_nonneg u0.le (sub_nonneg.mpr hq)) hlast.le
  rw [← mul_div_assoc, div_le_div_iff₀ p0 u0, div_eq_div_iff p0.ne' u0.ne']
  refine ⟨by linarith only [gap, hfirst, hsecond], fun eq => ⟨?_, ?_⟩⟩
  · have hz : (p*u-1)*(u-p) = 0 := by linarith only [gap, eq, hfirst, hsecond]
    rcases mul_eq_zero.mp hz with h | h
    · exact (eq_div_iff u0.ne').mpr (sub_eq_zero.mp h)
    · have p1 : p = 1 := by linarith
      have u1 : u = 1 := by linarith
      rw [p1, u1, div_one]
  · by_contra ne
    have hs := mul_pos (mul_pos u0 (sub_pos.mpr (lt_of_le_of_ne hq ne))) hlast
    linarith only [gap, eq, hfirst, hs]

/-- The narrow branch need not satisfy W ≤ U / u². Absorb the first
ratio using the sharp quadratic inequality, then bound every remaining
ratio by u + 1. -/
theorem narrow_transfer {u p q : ℚ} {r : ℕ} (hu : 1 ≤ u) (hp : 1 / u ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) (hr : 1 ≤ r) :
    Transfer u (u * (u+1)) (p+q) p 1 r := by
  obtain _ | r := r
  · omega
  have u0 : 0 < u := zero_lt_one.trans_le hu
  have p0 := (div_pos zero_lt_one u0).trans_le hp
  have hratio : (p+q) / p ≤ u+1 := by
    apply (div_le_iff₀ p0).mpr
    linarith only [(div_le_iff₀ u0).mp hp, hq]
  have hpos := div_pos (add_pos p0 (p0.trans_le hpq)) p0
  have hpowers := pow_le_pow_left₀ hpos.le hratio r
  have h1 : u * (u+1) / u = u+1 := mul_div_cancel_left₀ _ u0.ne'
  have h2 : u * (u+1) / u^(1+1) = 1 / u + 1 := by
    rw [div_add_one u0.ne']
    apply (div_eq_div_iff (pow_pos u0 2).ne' u0.ne').mpr
    ring
  have h3 : (1 / u + 1) * (u+1) = (u+1)^2 / u := by
    rw [div_add_one u0.ne', div_mul_eq_mul_div]
    congr 1
    ring
  obtain ⟨hb, heq⟩ := narrow_base hu hp hpq hq
  have hlast := mul_le_mul_of_nonneg_left hpowers (div_nonneg (sq_nonneg (u+1)) u0.le)
  unfold Transfer
  rw [← transfer_identity, h1, h2, pow_succ' ((p+q) / p), pow_succ' (u+1) r,
    ← mul_assoc, ← mul_assoc, h3]
  refine ⟨(mul_le_mul_of_nonneg_right hb (pow_pos hpos r).le).trans hlast, fun ne => ?_⟩
  have hne : (p+q) * ((p+q) / p) ≠ (u+1)^2 / u := by
    intro e
    obtain ⟨ep, eq⟩ := heq e
    exact ne (by rw [ep,eq])
  exact (mul_lt_mul_of_pos_right (lt_of_le_of_ne hb hne) (pow_pos hpos r)).trans_le hlast

/-- For unequal denominator data, the product has one factor strictly
below u. -/
private theorem det_short {a b D u : ℕ} (hu : 0 < u) (ha : a < u) (hb : b ≤ u)
    (h : D*u < a*b*(u+2)) : D ≤ u*(u+1) := by
  have h' : D < a*(u+2) := (Nat.mul_lt_mul_right hu).mp (calc
    D*u < a*b*(u+2) := h
    _ ≤ a*u*(u+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = a*(u+2)*u := by ring)
  nlinarith

/-- In the rank-one branch the two homogeneous columns have last entries
a,b. Equal maximal denominators force the determinant to be a multiple of u.
The strict input is the width bound with denominators cleared. -/
theorem narrow_determinant {a b u : ℕ} {z w : ℤ} (hu : 0 < u) (ha : a ≤ u) (hb : b ≤ u)
    (h : (z*b-w*a).natAbs * u < a*b*(u+2)) :
    (z*b-w*a).natAbs ≤ u*(u+1) := by
  rcases ha.eq_or_lt with rfl | lt
  · rcases hb.eq_or_lt with rfl | lt
    · rw [← sub_mul, Int.natAbs_mul, Int.natAbs_natCast] at h ⊢
      have hk : (z-w).natAbs < b+2 := by
        apply (Nat.mul_lt_mul_right hu).mp
        apply (Nat.mul_lt_mul_right hu).mp
        exact h.trans_eq (by ring)
      rw [Nat.mul_comm (z-w).natAbs]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [Nat.mul_comm a b] at h
      exact det_short hu lt le_rfl h
  · exact det_short hu lt hb h

/-- The preceding determinant bound in terms of the distance between
the two projected rational points. -/
theorem narrow_determinant_width {a b u : ℕ} {z w : ℤ} (hu : 0 < u)
    (ha : 0 < a) (hb : 0 < b) (hau : a ≤ u) (hbu : b ≤ u)
    (h : |(z : ℚ) / a - (w : ℚ) / b| < 1 + 2 / (u : ℚ)) :
    (z*b-w*a).natAbs ≤ u*(u+1) := by
  have a0 : 0 < (a : ℚ) := by exact_mod_cast ha
  have b0 : 0 < (b : ℚ) := by exact_mod_cast hb
  have u0 : 0 < (u : ℚ) := by exact_mod_cast hu
  rw [div_sub_div _ _ a0.ne' b0.ne', abs_div, abs_of_pos (mul_pos a0 b0),
    one_add_div u0.ne', div_lt_div_iff₀ (mul_pos a0 b0) u0] at h
  apply narrow_determinant hu hau hbu
  have he : ((z*b-w*a).natAbs : ℚ) * u < (a : ℚ) * b * (u+2 : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, mul_comm (w : ℚ) (a : ℚ), mul_comm ((a : ℚ) * b)]
    exact h
  exact_mod_cast he

end Hollow

assert_kernel_only Hollow.Transfer.scaled
assert_kernel_only Hollow.wide_transfer
assert_kernel_only Hollow.narrow_base
assert_kernel_only Hollow.narrow_transfer
assert_kernel_only Hollow.narrow_determinant
assert_kernel_only Hollow.narrow_determinant_width
