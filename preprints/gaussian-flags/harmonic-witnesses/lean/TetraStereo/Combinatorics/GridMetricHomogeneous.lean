import TetraStereo.Combinatorics.GridMetricDiagram

/-! Scaling all flags by one weight commutes with metric addition and
normalized replication. Midpoint uniqueness does the work, so no
independence or associativity hypothesis is needed. At a nonpositive
weight every flag collapses to the origin. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedSelection Replication
noncomputable section
variable {L : Type*} [CompleteLattice L] {R : Rank L} (G : Geometry R)

theorem scale_nonpos {c : ℝ} (hc : c ≤ 0) (A : Flag R) : scale G c A = origin G := by
  rw [scale,dif_neg (not_lt_of_ge hc)]

theorem scale_origin (c : ℝ) : scale G c (origin G) = origin G := by
  by_cases hc : 0 < c
  · apply Flag.ext
    intro t
    rw [scaledCut G _ hc]
    change (if t/c ≤ 0 then ⊤ else ⊥ : L) = (if t ≤ 0 then ⊤ else ⊥)
    simp only [div_le_iff₀ hc,zero_mul]
  rw [scale,dif_neg hc]

theorem scale_comm (c d : ℝ) (A : Flag R) :
    scale G c (scale G d A) = scale G d (scale G c A) := by
  by_cases hc : 0 < c
  · by_cases hd : 0 < d
    · apply Flag.ext
      intro t
      rw [scaledCut G _ hc,scaledCut G _ hd,scaledCut G _ hd,scaledCut G _ hc]
      rw [div_right_comm]
    rw [scale_nonpos G (le_of_not_gt hd),scale_nonpos G (le_of_not_gt hd),scale_origin]
  rw [scale_nonpos G (le_of_not_gt hc),scale_nonpos G (le_of_not_gt hc),scale_origin]

theorem sq_homogeneous (c : ℝ) (A B : Flag R) :
    sq G (scale G c A) (scale G c B) = (max c 0)^2 * sq G A B := by
  by_cases hc : 0 < c
  · rw [sq_scales G A B hc.le hc.le,max_eq_left hc.le]
    ring
  rw [scale,dif_neg hc,scale,dif_neg hc,sq_same,max_eq_right (le_of_not_gt hc)]
  norm_num

theorem scale_half (c : ℝ) (A B : Flag R) :
    scale G c (half G A B) = half G (scale G c A) (scale G c B) := by
  apply unique
  · rw [sq_homogeneous,sq_homogeneous,sq_symm G A (half G A B),
      mul_left_comm,half_left]
  · rw [sq_homogeneous,sq_homogeneous,sq_symm G B (half G A B),
      mul_left_comm,half_right]

theorem scale_plus (c : ℝ) (A B : Flag R) :
    scale G c (plus G A B) = plus G (scale G c A) (scale G c B) := by
  rw [← twice_half G A B,scale_comm,scale_half,twice_half]

variable {S : Rules} {ι : Type}

theorem scale_iter (c : ℝ) (F : ι → Flag (termRank S)) (l : List ι) :
    scale (realized S) c (iter F l) = iter (fun i => scale (realized S) c (F i)) l := by
  induction l with
  | nil => exact scale_origin _ _
  | cons i l ih => rw [iter,scale_plus,ih,iter]

theorem scale_mean (c : ℝ) (F : ι → Flag (termRank S)) (l : List ι) :
    scale (realized S) c (mean F l) = mean (fun i => scale (realized S) c (F i)) l := by
  rw [mean,scale_comm,scale_iter,mean]

#print axioms scale_nonpos
#print axioms scale_origin
#print axioms scale_comm
#print axioms sq_homogeneous
#print axioms scale_half
#print axioms scale_plus
#print axioms scale_iter
#print axioms scale_mean
end
end Graviterra.GridMetric
