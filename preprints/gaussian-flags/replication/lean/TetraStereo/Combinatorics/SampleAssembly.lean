import TetraStereo.Combinatorics.LossAction
import TetraStereo.Combinatorics.SampleMean

/-! # Independent permutations after making copies

Each output block uses its own internal permutation, shared among all
columns on the block. One action implements these choices on the entire
rank table, including the normalized sums.
-/
namespace Graviterra.Passage.Sample
open SignedOrbit SignedSelection GridMetric RankForcing RankForcing.Table
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S) {ι : Type}
local notation "Y" => Family.series (universeOf h)
local notation "Z" => realized (Series.target (Family.series (universeOf h)))

private theorem combine (s : ι → Finset ℕ) (dis : Pairwise fun i j => Disjoint (s i) (s j))
    (g : ι → Perm) (scope : ∀ i, Within (s i) (g i).val) (l : Finset ι) :
    ∃ f : Perm, ∀ i (a : Flag (termRank S)), Located h (s i) a →
      (i ∈ l → relabel h f a = relabel h (g i) a) ∧ (i ∉ l → relabel h f a = a) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    refine ⟨1,fun i a _ => ⟨fun e => (Finset.notMem_empty _ e).elim,fun _ => ?_⟩⟩
    unfold relabel
    rw [show (⟨rename 1,h.action 1⟩ : Term.rankPermutations S) = 1 from
      Subtype.ext rename_one,act_one]
  | insert j l hj ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨g j * f,fun i a p => ?_⟩
    rw [relabel_mul]
    by_cases eq : i = j
    · subst i
      rw [(hf j a p).2 hj]
      exact ⟨fun _ => rfl,fun z => (z (Finset.mem_insert_self _ _)).elim⟩
    by_cases m : i ∈ l
    · rw [(hf i a p).1 m,LossGrid.fixed_off h (p.rename (scope i)) (scope j) (dis eq)]
      exact ⟨fun _ => rfl,fun z => (z (Finset.mem_insert_of_mem m)).elim⟩
    rw [(hf i a p).2 m,LossGrid.fixed_off h p (scope j) (dis eq)]
    exact ⟨fun z => ((Finset.mem_insert.mp z).elim eq m).elim,fun _ => rfl⟩

theorem assemble [Fintype ι] (s : ℕ → ι → Finset ℕ)
    (dis : ∀ k, Pairwise fun i j => Disjoint (s k i) (s k j))
    (g : ι → ℕ → Perm) (scope : ∀ i k, Within (s k i) (g i k).val) :
    ∃ σ : Term.rankPermutations (Y).target, ∀ i (a : Sample h),
      (∀ k, Located h (s k i) (a.atStage k)) →
      act σ ((Y).reading a) = act (action h (g i)) ((Y).reading a) := by
  choose f e using fun k => combine h (s k) (dis k) (fun i => g i k) (fun i => scope i k)
    Finset.univ
  refine ⟨action h f,fun i a p => ?_⟩
  rw [action_read,action_read]
  exact congrArg (Y).reading (stage_ext h fun k => (e k i _ (p k)).1 (Finset.mem_univ _))

theorem act_mean (σ : Term.rankPermutations (Y).target)
    (F G : ι → Sample h) (e : ∀ i, act σ ((Y).reading (F i)) = (Y).reading (G i))
    (l : List ι) :
    act σ ((Y).reading (meanOf F l)) = (Y).reading (meanOf G l) := by
  rw [meanOf_read,meanOf_read,normalized,normalized]
  have m : act σ (sumList (Z) (fun i => (Y).reading (F i)) l) =
      sumList (Z) (fun i => (Y).reading (G i)) l := by
    induction l with
    | nil => exact (rigid σ).zero
    | cons i l ih => rw [sumList,sumList,act_add,ih,e]
  exact ((rigid σ).scale _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) _).trans
    (congrArg (scale (Z) _) m)

#print axioms assemble
#print axioms act_mean
end
end Graviterra.Passage.Sample
