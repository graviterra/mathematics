import TetraStereo.Gaussian.ProbabilityWeightsCore

/-!
# Graviterra — the two-dimensional score estimate

Center both non-generic responses at the reference response.
Their combined absolute error is the only budget required.
-/

noncomputable section
namespace Graviterra.ProbabilityMask

theorem blend_bound {p q r t a b c d ε : ℝ}
    (e : |p-r| + |q-r| ≤ t) (h : max |a-c| |b-d| ≤ ε) :
    |(a*p + b*q + (1-a-b)*r) - (c*p + d*q + (1-c-d)*r)| ≤ ε*t := by
  have eq : (a*p + b*q + (1-a-b)*r) - (c*p + d*q + (1-c-d)*r) =
      (a-c)*(p-r) + (b-d)*(q-r) := by ring
  have w := max_le_iff.mp h
  have nonneg := (abs_nonneg _).trans w.1
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right w.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right w.2 (abs_nonneg _))).trans
      ((mul_add _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left e nonneg))

#print axioms blend_bound

end Graviterra.ProbabilityMask
