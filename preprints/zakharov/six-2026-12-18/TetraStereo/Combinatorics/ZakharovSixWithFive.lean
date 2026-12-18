import TetraStereo.Combinatorics.FiveStable
import TetraStereo.Combinatorics.ZakharovSixCritical
import TetraStereo.Combinatorics.ZakharovSixFlats
import TetraStereo.Combinatorics.ZakharovSixExposure

/-!
# The reduction with the mathematics repository's dimension-five proof

Compile in the combined source tree described in FORMALIZATION.md.
The equivalence still leaves emptiness of the critical class open.
-/

namespace Zakharov.Six

theorem exceptional_six
    (bad : ¬ ∃ M : ℕ, ∀ p ≥ M, p.Prime → weak p 6 = Geometric.polytopeMax 6) :
    97 ≤ Geometric.polytopeMax 6 + 1 ∧ Residual (Geometric.polytopeMax 6 + 1) := by
  rw [Geometric.polytopeMax_eq] at bad ⊢
  exact failure_residual Zakharov.stable_five bad

theorem conjecture_six_of_no_residual
    (h : ¬ Residual (Geometric.polytopeMax 6 + 1)) :
    ∃ M : ℕ, ∀ p ≥ M, p.Prime → weak p 6 = Geometric.polytopeMax 6 :=
  by_contra fun bad => h (exceptional_six bad).2

assert_kernel_only exceptional_six
assert_kernel_only conjecture_six_of_no_residual

/-- This is an equivalence, with no unproved premise about dimension five.
Emptiness of the critical class is the remaining mathematical question. -/
theorem conjecture_six_iff :
    (∃ M : ℕ, ∀ p ≥ M, p.Prime → weak p 6 = Geometric.polytopeMax 6) ↔
      ¬ Critical (Geometric.polytopeMax 6 + 1) := by
  rw [Geometric.polytopeMax_eq]
  exact stable_iff_no_critical Zakharov.stable_five

assert_kernel_only conjecture_six_iff

section Sections
variable {K : Type} [Field K] [CharZero K] {n m h k d : ℕ}

/-- Every sublist containing at least half the labels has a comparison
exposed to any prescribed nonzero subspace, even away from maximal rank. -/
theorem exposed_on_half (M : PrimeModel K) (hd : h + (k+1) = 6)
    {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}
    (ha : Admissible X Y) (hn : L 6 < n) (e : Fin m ↪ Fin n) (hm : n ≤ 2*m)
    {V : Submodule K (Fin (k+1) → K)} (hv : V ≠ ⊥) :
    ∃ w, Exposed (X ∘ e) (Y ∘ e) V w := by
  have dim : h + k = 5 := by omega
  have step : 2 * L 5 ≤ L 6 := dimension_step 5
  apply M.exposed_on (Zakharov.through_five (h+k) dim.le) ha e _ hv
  rw [dim]
  omega

assert_kernel_only exposed_on_half

theorem flat_through_five (M : PrimeModel K) (hd : d ≤ 5)
    {Y : Fin n → Fin k → K} (ha : Plain Y)
    (e : Fin m ↪ Fin n) (Z : Fin m → Fin d → K)
    (c : Fin k → K) (A : (Fin d → K) →ₗ[K] (Fin k → K))
    (recover : ∀ i, Y (e i) = c + A (Z i)) : m ≤ L d :=
  M.flat_bound ha (Zakharov.through_five d hd) e Z c A recover

theorem four_at_site (M : PrimeModel K) {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin 2 → K}
    (ha : Admissible X Y) (e : Fin m ↪ Fin n) (c : Fin h → ℚ)
    (site : ∀ i, X (e i) = c) : m ≤ 4 :=
  (M.site_bound ha (Zakharov.through_five 2 (by decide)) e c site).trans Zakharov.L_two.le

theorem nine_at_site (M : PrimeModel K) {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin 3 → K}
    (ha : Admissible X Y) (e : Fin m ↪ Fin n) (c : Fin h → ℚ)
    (site : ∀ i, X (e i) = c) : m ≤ 9 :=
  (M.site_bound ha (Zakharov.through_five 3 (by decide)) e c site).trans Zakharov.three_exact.le

theorem nine_on_line (M : PrimeModel K) {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin 2 → K}
    (ha : Admissible X Y) (e : Fin m ↪ Fin n) (B : Fin m → Fin 1 → ℚ)
    (c : Fin h → ℚ) (A : (Fin 1 → ℚ) →ₗ[ℚ] (Fin h → ℚ))
    (line : ∀ i, X (e i) = c + A (B i)) : m ≤ 9 :=
  (M.projected_bound ha (Zakharov.through_five 3 (by decide)) e B c A line).trans
    Zakharov.three_exact.le

assert_kernel_only flat_through_five
assert_kernel_only four_at_site
assert_kernel_only nine_at_site
assert_kernel_only nine_on_line
end Sections

#print axioms Zakharov.Six.exceptional_six
#print axioms Zakharov.Six.conjecture_six_of_no_residual
#print axioms Zakharov.Six.conjecture_six_iff

end Zakharov.Six
