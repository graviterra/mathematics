import TetraStereo.Combinatorics.UniversalTwistMeanSign

/-! # A decision by the dot product of the two end sums

When each assignment admits a strict transverse support, the worst pairwise dot
product with all signs equal beats that with the right signs reversed exactly
when the two end sums have positive dot product. Equality is preserved.
The support hypothesis excludes cases where a sign already fails feasibility. -/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Twist.Mean
open HexagonStrip
open scoped InnerProductSpace

variable {axis a b c d m n : V}

def worst (a b c d : V) : ℝ := min (min ⟪a,b⟫_ℝ ⟪c,d⟫_ℝ) (low a b c d)

theorem worst_eq_low (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hd : Ray axis d) (hm : Ray axis m) (hn : Ray axis n)
    (am : 0 < ⟪a,m⟫_ℝ) (bm : 0 < ⟪b,m⟫_ℝ) (cm : 0 < ⟪c,m⟫_ℝ) (dm : 0 < ⟪d,m⟫_ℝ)
    (an : 0 < ⟪a,n⟫_ℝ) (bn : 0 < ⟪b,n⟫_ℝ) (cn : ⟪c,n⟫_ℝ < 0) (dn : ⟪d,n⟫_ℝ < 0) :
    worst a b c d = low a b c d := by
  have l := Mean.split ne ha hb hc hm hn am bm cm an bn cn
  have r := Mean.split ne hc hd ha hm hn.neg cm dm am
    (by rwa [inner_neg_right,neg_pos]) (by rwa [inner_neg_right,neg_pos])
    (by rwa [inner_neg_right,neg_lt_zero])
  rw [real_inner_comm a c,real_inner_comm a d] at r
  apply min_eq_right
  apply le_min
  · exact le_trans (le_min (min_le_of_left_le (min_le_left _ _))
      (min_le_of_right_le (min_le_right _ _))) l.le
  · exact le_trans (le_min (min_le_of_left_le (min_le_left _ _))
      (min_le_of_right_le (min_le_left _ _))) r.le

theorem decision (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hd : Ray axis d) (hm : Ray axis m) (hn : Ray axis n)
    (am : 0 < ⟪a,m⟫_ℝ) (bm : 0 < ⟪b,m⟫_ℝ) (cm : 0 < ⟪c,m⟫_ℝ) (dm : 0 < ⟪d,m⟫_ℝ)
    (an : 0 < ⟪a,n⟫_ℝ) (bn : 0 < ⟪b,n⟫_ℝ) (cn : ⟪c,n⟫_ℝ < 0) (dn : ⟪d,n⟫_ℝ < 0) :
    (worst a b (-c) (-d) < worst a b c d ↔ 0 < ⟪a+b,c+d⟫_ℝ) ∧
    (worst a b c d = worst a b (-c) (-d) ↔ ⟪a+b,c+d⟫_ℝ = 0) ∧
    (worst a b c d < worst a b (-c) (-d) ↔ ⟪a+b,c+d⟫_ℝ < 0) := by
  have z := worst_eq_low ne ha hb hc hd hm hn am bm cm dm an bn cn dn
  have e := worst_eq_low ne ha hb hc.neg hd.neg hn hm an bn
    (by rwa [inner_neg_left,neg_pos]) (by rwa [inner_neg_left,neg_pos]) am bm
    (by rwa [inner_neg_left,neg_lt_zero]) (by rwa [inner_neg_left,neg_lt_zero])
  rw [z,e,low_neg]
  have t := cross_sign ne ha hb hc hd (budget ne ha hb hc hd hm hn am bm cm dm an bn cn dn)
  rw [← t.1,← t.2.1,← t.2.2]
  exact ⟨by constructor <;> intro <;> linarith,by constructor <;> intro <;> linarith,
         by constructor <;> intro <;> linarith⟩

assert_kernel_only worst_eq_low
assert_kernel_only decision
end TetraStereo.Combinatorics.Universal.Twist.Mean
