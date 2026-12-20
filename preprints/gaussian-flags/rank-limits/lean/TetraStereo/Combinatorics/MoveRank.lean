import TetraStereo.Combinatorics.MoveSubgroup
import TetraStereo.Combinatorics.AlignIdentification

/-! # Asymptotic invariance of all matrix term ranks

One finite family of labels suffices even for repeated, varying thresholds.
The choices for another diagram may be unrelated.
-/
namespace Graviterra.Passage.Series
open Filter Topology RankForcing RankForcing.Table GridMetric AlphabetPlacement
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι β : Type}
  (X : Series h ι) {L : Filter ℕ} {n : ℕ} {g : Equiv.Perm ι}

def withLevels (g : Equiv.Perm ι) (β : Type) : Equiv.Perm (ι × β) :=
  g.prodCongr (Equiv.refl β)

private theorem finite_cost (L : Filter ℕ) (a : Term (ι × β) n) :
    ∃ I : Finset ι, ∀ e : ℕ → (ι × β) → ℝ,
      (∀ i ∈ I, ∀ t, Tendsto (fun k => e k (i,t)) L (𝓝 0)) →
      Tendsto (fun k => Table.cost (e k) a) L (𝓝 0) := by
  classical
  induction a with
  | all | zero => exact ⟨∅,fun _ _ => tendsto_const_nhds⟩
  | gen i => exact ⟨{i.1},fun _ d => d i.1 (Finset.mem_singleton_self _) i.2⟩
  | meet _ _ l r | join _ _ l r =>
    obtain ⟨I,u⟩ := l
    obtain ⟨J,v⟩ := r
    refine ⟨I ∪ J,fun e d => ?_⟩
    have x := u e (fun i p => d i (Finset.mem_union_left _ p))
    have y := v e (fun i p => d i (Finset.mem_union_right _ p))
    simpa only [cost,add_zero] using x.add y
  | push _ _ u | pull _ _ u => exact u

def timed (t : ℕ → β → ℝ) (k : ℕ) : Rules (ι × β) :=
  cutRules S (fun i => X.used k i.1) (fun i => t k i.2)

theorem asymptotic_ranks [L.NeBot] (tends : L ≤ atTop) (m : g ∈ X.movesGroup L)
    (t : ℕ → β → ℝ) (a : Term (ι × β) n) :
    Tendsto (fun k => dist ((X.timed t k).r (Term.rename (withLevels g β) a))
      ((X.timed t k).r a)) L (𝓝 0) := by
  obtain ⟨I,d⟩ := finite_cost L a
  obtain ⟨σ,u⟩ := m I
  let e := fun (k : ℕ) (i : ι × β) =>
    cutGap (X.used k (g i.1)) (act (σ k) (X.used k i.1)) (t k i.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (d e (fun i p z => X.move_gap tends (u i p) (fun k => t k z))) (fun _ => dist_nonneg) ?_
  exact fun k => move_bound (fun i : ι × β => X.used k i.1) (fun i => t k i.2)
    (withLevels g β) (fun _ => rfl) (σ k) a

theorem target_move (m : g ∈ X.movesGroup along) :
    withLevels g ℚ ∈ Term.rankPermutations X.target := by
  intro k a
  apply dist_eq_zero.mp
  exact tendsto_nhds_unique ((rankLim X.stage (Term.rename (withLevels g ℚ) a)).dist
    (rankLim X.stage a)) (X.asymptotic_ranks refines m (fun _ (t : ℚ) => (t:ℝ)) a)

theorem real_move (m : g ∈ X.movesGroup along) :
    withLevels g ℝ ∈ Term.rankPermutations X.realRules := by
  intro k a
  apply dist_eq_zero.mp
  exact tendsto_nhds_unique ((X.real_passage (Term.rename (withLevels g ℝ) a)).dist
    (X.real_passage a)) (X.asymptotic_ranks refines m (fun _ t => t) a)

#print axioms asymptotic_ranks
#print axioms target_move
#print axioms real_move
end
end Graviterra.Passage.Series
