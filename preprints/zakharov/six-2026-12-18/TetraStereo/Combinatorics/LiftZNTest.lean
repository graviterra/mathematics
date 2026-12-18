import TetraStereo.Combinatorics.LiftZNPairs
/-! Cardinalities count distinct encoded profiles and distinct affine candidates.
No claim that all of the candidates arise as actual lifts is needed here. -/
namespace Zakharov.Family.LiftZ.Nineteen

private def ascending : List ℕ → Bool
| [] => true
| [_] => true
| a::b::xs => a < b && ascending (b::xs)

private theorem strict (l : List ℕ) (ok : ascending l) : l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b xs =>
      rw [ascending,Bool.and_eq_true,decide_eq_true_eq] at ok
      have p := ih ok.2
      refine List.pairwise_cons.mpr ⟨?_,p⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|h
      · exact ok.1
      · exact lt_trans ok.1 ((List.pairwise_cons.mp p).1 c h)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem count_profiles : codes.length = 588 ∧ codes.Nodup := by
  refine ⟨by decide +kernel,?_⟩
  exact (strict codes (by decide +kernel)).imp (fun h => ne_of_lt h)

theorem count_rows : eligible.length = 36 ∧ eligible.Nodup := by decide +kernel

theorem count_pairs : patterns.flatten.length = 90 ∧ patterns.flatten.Nodup := by decide +kernel

assert_kernel_only count_profiles
assert_kernel_only count_rows
assert_kernel_only count_pairs
end Zakharov.Family.LiftZ.Nineteen
