import TetraStereo.Combinatorics.LeapPoseBridge
import TetraStereo.Combinatorics.LeapPoseRational

/-! # Unbounded minimal obstructions at arbitrarily small axial tolerance

The grid entries are rational for every real pair of squared tolerances
in the stated range. Witnesses are real unit directions. The direct
interval bound is independent of the requested number of probes.
-/
namespace TetraStereo.Combinatorics.Universal.LeapPose
open HexagonStrip
open Pose.Grid (IsRatVec)
open scoped InnerProductSpace
noncomputable section

structure Minimal (n : ℕ) (M u t : ℝ) : Prop where
  count : Fintype.card (Row n) = n+2
  input : ∀ i : Row n, IsRatVec (axis M i) ∧ IsRatVec (ray M i) ∧
    axis M i ≠ 0 ∧ ray M i ≠ 0 ∧ ⟪axis M i,ray M i⟫_ℝ = 0
  distinct : Function.Injective (fun i : Row n => (axis M i,ray M i))
  infeasible : ¬ ∃ m : V, ∀ i : Row n, Test M u t i m
  deletion : ∀ i : Row n, ∃ m : V, ‖m‖^2 = 1 ∧ ¬ Test M u t i m ∧
    ∀ j : Row n, j ≠ i → Test M u t j m
  subsets : ∀ s : Set (Row n), (∃ m : V, ‖m‖^2 = 1 ∧ ∀ i ∈ s, Test M u t i m) ↔ s ≠ Set.univ

variable {n : ℕ} {M : ℚ} {R t u : ℝ}

theorem minimal (h : Good n M R t) : Minimal n M (1/(R+1)) t where
  count := by simp [Row]
  input i := ⟨(rational M i).1,(rational M i).2,frame M i⟩
  distinct := by
    intro i j e
    by_contra ne
    obtain ⟨m,_,no,yes⟩ := omission h i
    have eq : axis (M:ℝ) i = axis (M:ℝ) j ∧ ray (M:ℝ) i = ray (M:ℝ) j :=
      Prod.mk.inj e
    apply no
    rw [Test,eq.1,eq.2]
    exact yes j (Ne.symm ne)
  infeasible := no_common h
  deletion := omission h
  subsets s := by
    constructor
    · rintro ⟨m,_,yes⟩ rfl
      exact no_common h ⟨m,fun j => yes j (Set.mem_univ _)⟩
    intro ne
    obtain ⟨i,hi⟩ := not_forall.mp (fun f : ∀ i, i ∈ s => ne (Set.eq_univ_of_forall f))
    obtain ⟨m,unit,_,yes⟩ := omission h i
    exact ⟨m,unit,fun j hj => yes j (fun e => hi (e ▸ hj))⟩

/-- The exact threshold formula works at every rational parameter M ≥ 4. -/
theorem fixed_pair (M : ℚ) (hM : 4 ≤ M) (n : ℕ) (hn : 3 ≤ n) :
    Minimal n M (1/(S (M:ℝ)+1)) (T M) :=
  minimal (exact_window hn (by exact_mod_cast hM : 4 ≤ (M:ℝ)))

/-- Keep the exact thresholds while choosing a new rational grid for each n. -/
theorem all_small (ht : 0 < t) (bt : t < 1) (hu : 0 < u) (bu : u ≤ (1-t)/100)
    (n : ℕ) (hn : 3 ≤ n) : ∃ M : ℚ, 4 ≤ M ∧ Minimal n M u t := by
  obtain ⟨M,R,h,rfl⟩ := small_window hn ht bt hu bu
  exact ⟨M,by exact_mod_cast h.size,minimal h⟩

assert_kernel_only minimal
assert_kernel_only fixed_pair
assert_kernel_only all_small
end
end TetraStereo.Combinatorics.Universal.LeapPose
