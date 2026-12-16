import TetraStereo.Combinatorics.LeapClosedCoordinates
import TetraStereo.Combinatorics.LeapClosedCover
import TetraStereo.Combinatorics.LeapClosedPair

/-!
# Exact closed search and an explicit gap for mixed strict and weak rows

The geometric equivalence holds for every nonnegative tightening. The uniform
coefficient bounds enter only when passing from closed to strict feasibility.
-/

namespace TetraStereo.Combinatorics.Gap

noncomputable section

/-- The pole and pair alternatives characterize simultaneous closed feasibility. -/
theorem search_exact (xs : List Plane) {e : ℝ} (he : 0 ≤ e) :
    (∃ x, Tight xs e x) ↔ Search xs e := by
  rw [exists_fits]
  constructor
  · intro h
    rcases coverage xs e h with all | ⟨p,hp,m,hm,hf,hj⟩
    · exact .inl ⟨true,(pole_pass xs e true).mp (all _ (pole_unit true))⟩
    · exact .inr ⟨p,hp,(pair_iff xs p he hp.2.2).mp ⟨m,hm,hf,hj⟩⟩
  · rintro (⟨s,h⟩|⟨p,hp,h⟩)
    · exact ⟨_,(pole_pass xs e s).mpr h⟩
    · obtain ⟨m,hm,_⟩ := (pair_iff xs p he hp.2.2).mpr h
      exact ⟨m,hm⟩

/-- Discharge the geometric hypothesis of the comparison-sign theorem. -/
theorem closed_search (xs : List Plane) (N : ℕ) : ClosedSearch xs N :=
  fun _ he _ => search_exact xs he.le

variable {xs : List Plane} {N : ℕ}

/-- A single explicit rational tightening decides existence. Every witness
of the tightened system also solves the original system. -/
theorem exact_gap (h : RowsBounded xs N) :
    ((∃ m, Original xs m) ↔ ∃ m, Tight xs (epsilon N) m) ∧
    ((∃ m, Original xs m) ↔ Search xs (epsilon N)) ∧
    (∀ m, Tight xs (epsilon N) m → Original xs m) :=
  explicit_gap h (closed_search xs N)

/-- Every positive step below the comparison bound has the same guarantee. -/
theorem full_window (h : RowsBounded xs N) {e : ℝ} (he : 0 < e)
    (hu : e < 1 / budget (scale N)) :
    ((∃ m, Original xs m) ↔ ∃ m, Tight xs e m) ∧
    ((∃ m, Original xs m) ↔ Search xs e) ∧
    (∀ m, Tight xs e m → Original xs m) := by
  have hs := (exact_gap h).2.1.trans (at_epsilon h he hu).symm
  exact ⟨hs.trans (search_exact xs he.le).symm,hs,fun _ => restore h he⟩

assert_kernel_only search_exact
assert_kernel_only closed_search
assert_kernel_only exact_gap
assert_kernel_only full_window

end
end TetraStereo.Combinatorics.Gap
