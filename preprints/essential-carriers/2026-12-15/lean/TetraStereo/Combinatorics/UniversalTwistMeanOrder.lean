import TetraStereo.Combinatorics.UniversalTwistMeanPair

/-! # When both signs are supported, a cross pair limits each margin -/
namespace TetraStereo.Combinatorics.Universal.Twist.Mean
open HexagonStrip HexagonOrbit
open scoped InnerProductSpace

private theorem arc {u p q : ℝ} (eq : (u-p*q)^2 = (1-p^2)*(1-q^2))
    (g : p*q < u) (hp : p ≤ 1) (hq : q ≤ 1) : min p q < u := by
  by_contra! e
  obtain ⟨l,r⟩ := le_min_iff.mp e
  have a : 0 < p*(1-q) := by linarith
  have b : 0 < q*(1-p) := by linarith
  have p0 := pos_of_mul_pos_left a (sub_nonneg.mpr hq)
  have q0 := pos_of_mul_pos_left b (sub_nonneg.mpr hp)
  have A := pos_of_mul_pos_right b q0.le
  have B := pos_of_mul_pos_right a p0.le
  have upper := mul_le_mul (show u-p*q ≤ p*(1-q) by linarith)
    (show u-p*q ≤ q*(1-p) by linarith) (sub_pos.mpr g).le a.le
  have gap := mul_pos (mul_pos A B) (show 0 < 1+p+q by linarith)
  linarith only [upper,gap,eq]

variable {axis a b c m n : V}

theorem split (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b) (hc : Ray axis c)
    (hm : Ray axis m) (hn : Ray axis n)
    (am : 0 < ⟪a,m⟫_ℝ) (bm : 0 < ⟪b,m⟫_ℝ) (cm : 0 < ⟪c,m⟫_ℝ)
    (an : 0 < ⟪a,n⟫_ℝ) (bn : 0 < ⟪b,n⟫_ℝ) (cn : ⟪c,n⟫_ℝ < 0) :
    min ⟪a,c⟫_ℝ ⟪b,c⟫_ℝ < ⟪a,b⟫_ℝ := by
  let w := ⟪c,m⟫_ℝ • n - ⟪c,n⟫_ℝ • m
  have ort : ⟪axis,w⟫_ℝ = 0 := by
    simp only [w,inner_sub_right,real_inner_smul_right,hm.orth,hn.orth,mul_zero,sub_zero]
  have wc : ⟪c,w⟫_ℝ = 0 := by
    simp only [w,inner_sub_right,real_inner_smul_right]; ring
  have aw : 0 < ⟪a,w⟫_ℝ := by
    simp only [w,inner_sub_right,real_inner_smul_right]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos cn am).trans (mul_pos cm an))
  have bw : 0 < ⟪b,w⟫_ℝ := by
    simp only [w,inner_sub_right,real_inner_smul_right]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos cn bm).trans (mul_pos cm bn))
  have g := mixed_gram a c w b c w
  simp only [plane ne ha.orth hc.orth ort,real_inner_self_eq_norm_sq,hc.unit,
    real_inner_comm b w,real_inner_comm b c,real_inner_comm c w,wc] at g
  have eq : 0 < (⟪a,b⟫_ℝ-⟪a,c⟫_ℝ*⟪b,c⟫_ℝ)*‖w‖^2 := by
    linarith only [g,mul_pos aw bw]
  have k := mixed_gram a b c a b c
  simp only [plane ne ha.orth hb.orth hc.orth,real_inner_self_eq_norm_sq,
    ha.unit,hb.unit,hc.unit,real_inner_comm a b,real_inner_comm a c,real_inner_comm b c] at k
  refine arc ?_ (sub_pos.mp (pos_of_mul_pos_left eq (sq_nonneg _))) ?_ ?_
  · linarith only [k]
  · simpa only [ha.unit,hc.unit,one_mul] using (le_abs_self _).trans (abs_real_inner_le_norm a c)
  · simpa only [hb.unit,hc.unit,one_mul] using (le_abs_self _).trans (abs_real_inner_le_norm b c)

assert_kernel_only split
end TetraStereo.Combinatorics.Universal.Twist.Mean
