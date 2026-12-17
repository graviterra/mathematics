import TetraStereo.Combinatorics.UniversalMolJointDichotomy
import TetraStereo.Combinatorics.UniversalMolJointCountPose

/-!
# Selecting a varying squared distance

Scan only pairs, even though the proper-motion count also observes signed
volumes. When infinitely many labelled poses exist, the selected pair
admits every value in some open interval. Exact replay at a prescribed
feasible value is equivalent to algebraicity of that value. No assertion
of a continuous path through the poses is needed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonStrip HexagonCage Moment Lens.Transport

variable {n : ℕ} (cs : List (Constraint (Fin n)))

/-- First pair in index order whose squared-distance range has interior.
Returns none for every finite pose set, including an infeasible request. -/
def spread : Option (Pair n) :=
  ((List.finRange n).product (List.finRange n)).find? fun ij => Choice.wide (rangeOf cs ij)

theorem spread_none_iff : spread cs = none ↔ FinitePoses cs := by
  rw [spread,List.find?_eq_none,← all_replay_iff]
  constructor
  · intro narrow p hp
    by_contra no
    obtain ⟨i,j,_,hi⟩ := missing_pair cs hp no
    obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (mem_interior_iff_mem_nhds.mp hi)
    exact narrow (i,j) (by simp) ((Choice.wide_interval _).mpr ⟨a,b,ha.trans hb,sub⟩)
  intro all ij _ wide
  obtain ⟨a,b,lt,sub⟩ := (Choice.wide_interval _).mp wide
  obtain ⟨t,trans,mem⟩ := ((Algebraic.countable ℚ ℝ).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr lt)
  obtain ⟨p,h,e⟩ := (rangeOf_iff cs ij t).mp (sub mem)
  apply trans
  change IsAlgebraic ℚ t
  rw [e]
  exact ((replays_iff _ _).mp (all p h)).2 ij.1 ij.2

theorem spread_some_iff_count_none : (∃ ij, spread cs = some ij) ↔ count cs = none := by
  rw [count_none_iff,← spread_none_iff]
  cases spread cs <;> simp

/-- A single retained distance admits exact replay at every algebraic
value in its range, including isolated points and endpoints. -/
theorem replay_distance_iff (ij : Pair n) (t : ℝ) (ht : t ∈ ray (rangeOf cs ij)) :
    (∃ q, Replays cs q ∧ t = sqTable q ij.1 ij.2) ↔ IsAlgebraic ℚ t := by
  obtain ⟨p,h,rfl⟩ := (rangeOf_iff cs ij t).mp ht
  constructor
  · rintro ⟨q,rep,e⟩
    rw [e]
    exact ((replays_iff _ _).mp rep).2 _ _
  intro alg
  have keep : ∀ j ∈ ([.inl ij] : List (Feature n)), IsAlgebraic ℚ (values p j) := by
    intro j hj
    rw [List.mem_singleton.mp hj]
    exact alg
  obtain ⟨q,hq,e⟩ := (replay_fiber h _).mpr keep
  exact ⟨q,hq,e _ List.mem_cons_self⟩

theorem spread_some {ij : Pair n} (hit : spread cs = some ij) :
    ij.1 ≠ ij.2 ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ t ∈ Set.Ioo a b,
      (∃ p, Realizes cs p ∧ t = sqTable p ij.1 ij.2) ∧
      ((∃ q, Replays cs q ∧ t = sqTable q ij.1 ij.2) ↔ IsAlgebraic ℚ t) := by
  unfold spread at hit
  have wide := List.find?_some hit
  obtain ⟨a,b,lt,sub⟩ := (Choice.wide_interval (rangeOf cs ij)).mp wide
  have nonneg : 0 ≤ a := by
    by_contra! neg
    obtain ⟨t,h₁,h₂⟩ := exists_between (lt_min lt neg)
    obtain ⟨p,_,e⟩ := (rangeOf_iff cs ij t).mp (sub ⟨h₁,(lt_min_iff.mp h₂).1⟩)
    exact (lt_min_iff.mp h₂).2.not_ge (e.symm ▸ sq_nonneg _)
  refine ⟨?_,a,b,nonneg,lt,fun t ht =>
    ⟨(rangeOf_iff cs ij t).mp (sub ht),replay_distance_iff cs ij t (sub ht)⟩⟩
  intro same
  obtain ⟨t,ha,hb⟩ := exists_between lt
  obtain ⟨p,_,e⟩ := (rangeOf_iff cs ij t).mp (sub ⟨ha,hb⟩)
  exact (nonneg.trans_lt ha).ne' (by simpa [sqTable,same] using e)

assert_kernel_only spread_none_iff
assert_kernel_only spread_some_iff_count_none
assert_kernel_only replay_distance_iff
assert_kernel_only spread_some
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
