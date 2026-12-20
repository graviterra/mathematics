import TetraStereo.Combinatorics.PassageRadius

/-! # Completeness of the full bounded realization

At coordinate k, select the last row, up to a prescribed finite search
depth, that satisfies all its distance comparisons with earlier rows.
Each fixed row eventually qualifies. Thus the selected rows go to infinity
even though we never intersect infinitely many large sets.

The argument works for any filter with a natural-valued depth tending to
infinity. Neither the input space nor the codomain has to be complete.
-/
namespace Graviterra.Passage
open Filter Topology Set
noncomputable section

variable {α M N I : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    {l : Filter α} {depth : α → ℕ}

/-- A diagonal for finite tests. No nesting of the acceptance sets is needed. -/
theorem finite_test_diagonal (grow : Tendsto depth l atTop) (ok : α → ℕ → Prop)
    (pass : ∀ n, ∀ᶠ k in l, ok k n) :
    ∃ d : α → ℕ, Tendsto d l atTop ∧ ∀ᶠ k in l, ok k (d k) := by
  classical
  refine ⟨fun k => Nat.findGreatest (ok k) (depth k), tendsto_atTop.mpr ?_, ?_⟩
  · intro n
    filter_upwards [grow.eventually (eventually_ge_atTop n), pass n] with k h a
    exact Nat.le_findGreatest h a
  · filter_upwards [pass 0] with k a
    exact Nat.findGreatest_spec (Nat.zero_le _) a

/-- Realizing all bounded columns up to eventual equality suffices for
completeness. Both the admissible set at each coordinate and the
bound on each column may vary. -/
theorem complete_of_bounded_columns [l.NeBot] (grow : Tendsto depth l atTop)
    (o : M) (P : α → Set M) (F : I → α → M) (g : I → N)
    (mem : ∀ i k, F i k ∈ P k)
    (bound : ∀ i, ∃ C : ℝ, ∀ᶠ k in l, dist (F i k) o ≤ C)
    (cover : ∀ f : α → M, (∀ k, f k ∈ P k) → (∃ C : ℝ, ∀ᶠ k in l, dist (f k) o ≤ C) →
      ∃ i, F i =ᶠ[l] f)
    (lim : ∀ i j, Tendsto (fun k => dist (F i k) (F j k)) l (𝓝 (dist (g i) (g j)))) :
    CompleteSpace (range g) := by
  let B (n : ℕ) := 1 / ((n : ℝ) + 1)
  refine Metric.complete_of_convergent_controlled_sequences B
    (fun n => by unfold B; positivity) ?_
  intro z hz
  choose u hu using fun n => (z n).property
  let ok (k : α) (n : ℕ) :=
    ∀ m ∈ Finset.range (n+1), dist (F (u m) k) (F (u n) k) < B m
  have pass (n : ℕ) : ∀ᶠ k in l, ok k n := by
    refine (eventually_all_finset _).mpr fun m hm => ?_
    have e : dist (g (u m)) (g (u n)) < B m := by
      rw [hu m, hu n]
      exact hz m m n le_rfl (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    exact (lim (u m) (u n)).eventually (gt_mem_nhds e)
  obtain ⟨d, grow', tests⟩ := finite_test_diagonal grow ok pass
  let f (k : α) := F (u (d k)) k
  have near (m : ℕ) : ∀ᶠ k in l, dist (F (u m) k) (f k) < B m := by
    filter_upwards [grow'.eventually (eventually_ge_atTop m), tests] with k hm h
    exact h m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have bounded : ∃ C : ℝ, ∀ᶠ k in l, dist (f k) o ≤ C := by
    obtain ⟨C,c⟩ := bound (u 0)
    refine ⟨B 0 + C, ?_⟩
    filter_upwards [near 0, c] with k a b
    exact (dist_triangle _ (F (u 0) k) _).trans
      (add_le_add ((dist_comm _ _).trans_le a.le) b)
  obtain ⟨i, rep⟩ := cover f (fun k => mem (u (d k)) k) bounded
  have close (m : ℕ) : dist (g (u m)) (g i) ≤ B m := by
    refine le_of_tendsto (lim (u m) i) ?_
    filter_upwards [near m,rep] with k h eq
    exact eq.symm ▸ h.le
  refine ⟨⟨g i, i, rfl⟩, Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  have small : Tendsto B atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds he))
  refine ⟨n, fun m hm => ?_⟩
  change dist (z m).val (g i) < ε
  rw [← hu m]
  exact (close m).trans_lt (hn m hm)

/-- The sets of admissible values can vary from stage to stage. -/
theorem complete_varying_range (o : M) (P : ℕ → Set M) (F : I → ℕ → M) (g : I → N)
    (mem : ∀ i k, F i k ∈ P k)
    (bound : ∀ i, ∃ C : ℝ, ∀ᶠ k in along, dist (F i k) o ≤ C)
    (cover : ∀ f : ℕ → M, (∀ k, f k ∈ P k) → (∃ C : ℝ, ∀ᶠ k in along, dist (f k) o ≤ C) →
      ∃ i, F i = f)
    (lim : ∀ i j, Tendsto (fun k => dist (F i k) (F j k)) along (𝓝 (dist (g i) (g j)))) :
    CompleteSpace (range g) := by
  refine complete_of_bounded_columns (tendsto_id.mono_left refines) o P F g mem bound ?_ lim
  intro f m b
  obtain ⟨i, e⟩ := cover f m b
  exact ⟨i, e.eventuallyEq⟩

/-- The selected simultaneous geometry is complete if every bounded
sequence is represented and pairwise distances have the selected limits. -/
theorem complete_realized_range (o : M) (P : Set M) (F : I → ℕ → M) (g : I → N)
    (mem : ∀ i k, F i k ∈ P)
    (bound : ∀ i, ∃ C : ℝ, ∀ᶠ k in along, dist (F i k) o ≤ C)
    (cover : ∀ f : ℕ → M, (∀ k, f k ∈ P) → (∃ C : ℝ, ∀ᶠ k in along, dist (f k) o ≤ C) →
      ∃ i, F i = f)
    (lim : ∀ i j, Tendsto (fun k => dist (F i k) (F j k)) along (𝓝 (dist (g i) (g j)))) :
    CompleteSpace (range g) :=
  complete_varying_range o (fun _ => P) F g mem bound cover lim

#print axioms finite_test_diagonal
#print axioms complete_of_bounded_columns
#print axioms complete_varying_range
#print axioms complete_realized_range
end
end Graviterra.Passage
