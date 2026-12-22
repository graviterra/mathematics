import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Graviterra — proportionality from duplicating a smaller part

Two bounded weights agree after normalization if either each part or its
complement can be doubled simultaneously in both weights.
-/

noncomputable section
namespace Graviterra.ProbabilityMask

variable {A : Type} {r s : A → ℝ} {m : ℝ}

theorem balance (hm : 0 ≤ m)
    (hr : ∀ x, 0 ≤ r x ∧ r x ≤ m) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1)
    (double : ∀ x, ∃ y, (r y = 2*r x ∧ s y = 2*s x) ∨
      (r y = 2*(m-r x) ∧ s y = 2*(1-s x))) (x : A) :
    r x = s x * m := by
  let error (x : A) := |r x - s x * m|
  let d := sSup (Set.range error)
  have b : BddAbove (Set.range error) := by
    refine ⟨m,?_⟩
    rintro _ ⟨y,rfl⟩
    have h := mul_le_of_le_one_left hm (hs y).2
    exact abs_le.mpr ⟨by linarith only [h,(hr y).1],
      by linarith only [(hr y).2,mul_nonneg (hs y).1 hm]⟩
  have bound (y : A) : error y ≤ d := le_csSup b (Set.mem_range_self _)
  have half : d ≤ d/2 := by
    refine csSup_le ⟨error x,Set.mem_range_self _⟩ ?_
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,ee⟩ := double y
    have eq : error z = 2*error y := by
      unfold error
      rcases ee with e|e
      · rw [e.1,e.2,show 2*r y - 2*s y*m = 2*(r y-s y*m) by ring,
          abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [e.1,e.2,show 2*(m-r y) - 2*(1-s y)*m = -(2*(r y-s y*m)) by ring,
        abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [eq,bound z]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((bound x).trans (by linarith only [half]))
    (abs_nonneg _)))

#print axioms balance

end Graviterra.ProbabilityMask
end
