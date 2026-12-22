import TetraStereo.Gaussian.ScalarPolarityCoordinates
import TetraStereo.Gaussian.ShearVariance
import Mathlib.Data.Finset.Max

/-!
# Graviterra — exact threshold convention for complementary words

A reversed non-strict cut needs a strict threshold. The maximum rejected
word supplies it, even if many words tie at the original threshold. When
no word was rejected we can use any number strictly below the threshold.
The construction allows arbitrary real coefficients and works separately
at every depth.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Shear
variable {N m : ℕ}

theorem reverse_threshold {I : Type} [Fintype I] (f : I → ℝ) (t : ℝ) :
    ∃ d : ℝ, ∀ i, -f i < d ↔ t ≤ f i := by
  classical
  let s := Finset.univ.filter (fun i => f i < t)
  have mem (i : I) : i ∈ s ↔ f i < t := by simp [s]
  by_cases h : s.Nonempty
  · obtain ⟨j,hj,maximal⟩ := Finset.exists_max_image s f h
    refine ⟨-f j,fun i => ?_⟩
    rw [neg_lt_neg_iff]
    exact ⟨fun a => le_of_not_gt fun b => a.not_ge (maximal _ ((mem i).mpr b)),
      fun b => ((mem j).mp hj).trans_le b⟩
  refine ⟨-t+1,fun i => ?_⟩
  have a : t ≤ f i := le_of_not_gt fun b => h ⟨i,(mem i).mpr b⟩
  exact ⟨fun _ => a,fun _ => (neg_le_neg a).trans_lt (lt_add_one _)⟩

theorem reversed_test (p : Shear.Test) (hN : 0 < N) (m : ℕ) :
    ∃ q : Shear.Test, ∀ w : Word m, q.score.value w < q.threshold N ↔
      p.threshold N ≤ p.score.value w := by
  obtain ⟨d,hd⟩ := reverse_threshold (fun w : Word m => p.score.value w) (p.threshold N)
  let q : Shear.Test := (-p.1,-p.2.1,-p.2.2.1,d/(N:ℝ)^2)
  have eq : q.threshold N = d := by
    change (N:ℝ)^2 * (d / (N:ℝ)^2) = d
    exact mul_div_cancel₀ _ (by positivity)
  have neg (a b c : ℝ) (x : Site) : triple (-a) (-b) (-c) x = - triple a b c x := by
    have z : triple 0 0 0 x = 0 := by simp [triple,signed]
    simpa only [zero_sub,z] using Shear.Test.triple_sub 0 a 0 b 0 c x
  refine ⟨q,fun w => ?_⟩
  have e : q.score.value w = -p.score.value w := by
    simp only [q,Shear.Test.score,weighted_sum,neg,Finset.sum_neg_distrib]
  rw [e,eq]
  exact hd w

theorem reverse_frame (p : Shear.Test) (hN : 0 < N) (m : ℕ) :
    ∃ q : Shear.Test, ∀ (F : Frame N) (y : Stage N m),
      (∀ x ∈ (Adapted.mk F p.score (p.threshold N) : Adapted N m).upper,
        basic N m x y = 0) ↔
      y ∈ (Adapted.mk (dualFrame F) q.score (q.threshold N) : Adapted N m).upper := by
  obtain ⟨q,hq⟩ := reversed_test p hN m
  refine ⟨q,fun F y => ?_⟩
  rw [orthogonal]
  exact ⟨fun a w hw => a w ((hq w).mp hw), fun a w hw => a w ((hq w).mpr hw)⟩

#print axioms reverse_threshold
#print axioms reversed_test
#print axioms reverse_frame

end Graviterra.Gaussian.Polarity
end
