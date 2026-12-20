import TetraStereo.Combinatorics.PassageCountable

/-! # Countably many approximants suffice per finite term -/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication
open scoped NNReal
noncomputable section

variable {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "X" => universeOf h
local notation "G" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

lemma From.merge {D : Set (Sample h)} {f g : ℕ → Finset (Sample h)}
    (u : From D f) (v : From D g) [DecidableEq (Sample h)] : From D (fun n => f n ∪ g n) := by
  constructor
  · exact fun _ _ r => Finset.union_subset_union (u.1 r) (v.1 r)
  intro n i m
  exact (Finset.mem_union.mp m).elim (u.2 n i) (v.2 n i)

theorem collect {n : ℕ} {b : Finset ℕ} {D : Finset ℕ → Set (Sample h)}
    (a : Term (Sample h × ℚ) n)
    (u : BlockProgram.onBlock (Series.ownCut (belongs D)) b a) :
    ∃ f : ℕ → Finset (Sample h), From (D b) f ∧
      ∀ J : Set (Sample h), (∀ k, ∀ i ∈ f k, i ∈ J) →
        ∀ E : Finset ℕ → Sample h → Prop, ∀ c, (∀ i, readout i ∈ generatedBy J → E c i) →
          BlockProgram.onBlock (Series.ownCut E) c a := by
  classical
  letI := GridMetric.metric (G)
  induction a with
  | zero | all =>
    exact ⟨fun _ => ∅,⟨monotone_const,fun _ _ m => False.elim (Finset.notMem_empty _ m)⟩,
      fun _ _ _ _ _ => trivial⟩
  | gen i =>
    change readout i.1 ∈ closure (readout '' D b) at u
    obtain ⟨v,m,l⟩ := mem_closure_iff_seq_limit.mp u
    choose w r e using (show ∀ k, ∃ z ∈ D b, readout z = v k from m)
    refine ⟨fun k => (Finset.range (k+1)).image w,⟨?_,?_⟩,?_⟩
    · exact fun i j z => Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ z))
    · intro k a ha
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
      exact r t
    intro J j E c q
    apply q
    apply mem_closure_iff_seq_limit.mpr
    exact ⟨v,fun k => ⟨w k,j k _ (Finset.mem_image_of_mem w (Finset.mem_range.mpr
      (Nat.lt_succ_self k))),e k⟩,l⟩
  | meet _ _ p q | join _ _ p q =>
    obtain ⟨f,r,z⟩ := p u.1
    obtain ⟨g,s,w⟩ := q u.2
    refine ⟨_,r.merge s,fun J m E c e => ?_⟩
    exact ⟨z J (fun k i d => m k i (Finset.mem_union_left _ d)) E c e,
      w J (fun k i d => m k i (Finset.mem_union_right _ d)) E c e⟩
  | push _ _ x | pull _ _ x =>
    obtain ⟨f,r,z⟩ := x u
    exact ⟨f,r,fun J m E c e => z J m E c e⟩

#print axioms From.merge
#print axioms collect
end
end Graviterra.Passage
