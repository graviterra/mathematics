import TetraStereo.Combinatorics.LeapFixedCut

/-!
# Lower bounds on fixed sampling lengths for the 210-ring

Only distance one needs the other prime hypotheses. At every distance
from two through sixty, the 5 and 7 hypotheses alone suffice for the
lower bound, even for arbitrary residue pairs and repeated readings.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed

open Finset Sparse

theorem bound57 {m d : ℕ} (hd : 2 ≤ d) (h : d ≤ 60)
    {L : Fin m → Fin 5} {R : Fin m → Fin 7} (sep : Separates d L R) : cost d ≤ m := by
  by_cases big : 6 ≤ d
  · exact parity_bound big h sep
  by_cases three : d = 3
  · subst d
    exact lower_15 sep
  exact exceptional_bound (by simp; omega) sep

theorem bound {m d : ℕ} (hd : 1 ≤ d) (h : d ≤ 60) {L : Fin m → ℕ}
    (design : Design 210 d L) : cost d ≤ m := by
  rcases hd.eq_or_lt with one|two
  · subst d
    exact at_one design
  exact bound57 two h (design 5 7 (by decide) (by decide) (by decide) (by decide) (by decide))

assert_kernel_only bound57
assert_kernel_only bound

end TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed
