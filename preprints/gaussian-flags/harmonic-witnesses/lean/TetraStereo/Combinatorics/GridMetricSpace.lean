import TetraStereo.Combinatorics.GridMetricCone

/-! # Weighted comparison and the metric triangle inequality -/
namespace Graviterra.GridMetric
open Replication
noncomputable section

variable {L : Type*} [CompleteLattice L] {R : Rank L} (G : Geometry R) (A B P : Flag R)

theorem sq_scales {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sq G (scale G a A) (scale G b B) = a*b*sq G A B +
      (a^2-a*b)*sq G A (origin G) + (b^2-a*b)*sq G B (origin G) := by
  rw [radial G A _ _ ha, sq_symm G A _, radial G B _ _ hb, radial G B _ _ hb,
      sq_same, sq_symm G B A]
  ring

/-- Homogeneous comparison also handles zero weights. -/
theorem weighted {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sq G (scale G (a+b) P) (half G (scale G (2*a) A) (scale G (2*b) B)) ≤
      (a+b)*(a*sq G P A + b*sq G P B) - a*b*sq G A B := by
  have m := cat G (scale G (2*a) A) (scale G (2*b) B) (scale G (a+b) P)
  have h := add_nonneg ha hb
  have ta := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha
  have tb := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb
  rw [sq_scales G _ _ h ta,sq_scales G _ _ h tb,sq_scales G _ _ ta tb] at m
  linarith only [m]

theorem triangle :
    Real.sqrt (sq G A B) ≤ Real.sqrt (sq G A P) + Real.sqrt (sq G P B) := by
  by_cases f : P = A
  · subst P; simp [sq_same]
  by_cases g : P = B
  · subst P; simp [sq_same]
  let a := Real.sqrt (sq G P B)
  let b := Real.sqrt (sq G A P)
  have ha : 0 < a := Real.sqrt_pos.mpr
    (lt_of_le_of_ne (cost_nonneg G P B) (Ne.symm (mt (sq_sep G P B).mp g)))
  have hb : 0 < b := Real.sqrt_pos.mpr
    (lt_of_le_of_ne (cost_nonneg G A P) (Ne.symm (mt (sq_sep G A P).mp (Ne.symm f))))
  have ih := (cost_nonneg G _ _).trans (weighted G A B P ha.le hb.le)
  have xa : sq G P B = a^2 := (Real.sq_sqrt (cost_nonneg G P B)).symm
  have xb : sq G A P = b^2 := (Real.sq_sqrt (cost_nonneg G A P)).symm
  rw [sq_symm G P A, xa, xb] at ih
  apply Real.sqrt_le_iff.mpr
  refine ⟨(add_pos hb ha).le, ?_⟩
  change sq G A B ≤ (b+a)^2
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [ih]

def metric : MetricSpace (Flag R) where
  dist A B := Real.sqrt (sq G A B)
  dist_self A := by rw [sq_same,Real.sqrt_zero]
  dist_comm A B := by rw [sq_symm]
  dist_triangle A P B := triangle G A B P
  eq_of_dist_eq_zero := by
    intro A B e
    apply (sq_sep G A B).mp
    rw [← Real.sq_sqrt (cost_nonneg G A B), e, zero_pow (by decide : 2 ≠ 0)]

#print axioms weighted
#print axioms triangle
#print axioms metric

end
end Graviterra.GridMetric

