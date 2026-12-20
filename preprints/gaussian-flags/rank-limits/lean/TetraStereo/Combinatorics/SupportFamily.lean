import TetraStereo.Combinatorics.PassageRadius
import TetraStereo.Combinatorics.AlignReal

/-! # Matrix independence of a bounded family on moving supports

Each pair of finite tests can use different disjoint placements in
the original geometry. A degenerate column requires no support. For
every other column the exceptional choice of a fallback axis is absent
on a set belonging to the common filter.
-/
namespace Graviterra.Passage.Family
open Filter Topology RankForcing RankForcing.Table GridMetric
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Family h ι) (owns : Finset ℕ → ι → Prop)
local notation "G" => realized S

theorem live_radius (i : ι) (z : X.length i ≠ 0) :
    ∀ᶠ k in along, 0 < radius (X.value k i) :=
  (X.tends i).eventually (lt_mem_nhds (lt_of_le_of_ne (X.nonneg i) (Ne.symm z)))

theorem used_local (i : ι) :
    ∀ᶠ k in along, ∀ b, (X.length i ≠ 0 → Based b (X.value k i)) →
      Based b (X.series.used k i) := by
  by_cases z : X.series.var i = 0
  · refine Eventually.of_forall fun k b _ t => ?_
    rw [Series.used,if_pos z]
    change Block b (if t ≤ 0 then ⊤ else ⊥ : (Term.universal S).seqTable.family 1)
    split
    · exact blockFull
    · exact blockZero
  have nz : X.length i ≠ 0 := by
    intro e
    apply z
    apply NNReal.eq
    change X.length i ^ 2 = (0:ℝ)
    rw [e,zero_pow (by decide : 2 ≠ 0)]
  filter_upwards [X.live_radius i nz] with k hk
  intro b u
  rw [X.series.active _ z]
  change Based b (X.fixed k i)
  rw [fixed,axis,if_pos hk,direction]
  exact ((u nz).scale _).scale _

/-- Only the finitely many active letters in one term constrain its placement. -/
theorem required {n : ℕ} {b : Finset ℕ} (a : Term (ι × ℚ) n)
    (ok : BlockProgram.onBlock (Series.ownCut owns) b a) :
    ∃ I : Finset ι, (∀ i ∈ I, owns b i ∧ X.length i ≠ 0) ∧
      ∀ᶠ k in along, ∀ p : Finset ℕ, (∀ i ∈ I, Based p (X.value k i)) →
        OnLeaves (fun i : ι × ℚ => Moving (fun _ => p) ((X.series.used k i.1).cut i.2)) a := by
  classical
  induction a with
  | zero | all =>
    exact ⟨∅,by simp,Eventually.of_forall fun _ _ _ => trivial⟩
  | gen i =>
    let I := if X.length i.1 = 0 then ∅ else ({i.1} : Finset ι)
    refine ⟨I,?_,?_⟩
    · unfold I
      split
      · simp
      next z => exact fun x u => (Finset.mem_singleton.mp u).symm ▸
        (show owns b i.1 ∧ X.length i.1 ≠ 0 from ⟨ok,z⟩)
    filter_upwards [X.used_local i.1] with k v
    exact fun p q => v p (fun z => q i.1 (by simp [I,z])) i.2
  | meet _ _ l r | join _ _ l r =>
    obtain ⟨I,u,a⟩ := l ok.1
    obtain ⟨J,v,e⟩ := r ok.2
    refine ⟨I ∪ J,fun i hi => (Finset.mem_union.mp hi).elim (u i) (v i),?_⟩
    filter_upwards [a,e] with k x y
    exact fun p q => ⟨x p (fun i t => q i (Finset.mem_union_left _ t)),
      y p (fun i t => q i (Finset.mem_union_right _ t))⟩
  | push _ _ u | pull _ _ u => exact u ok

def DisjointTests : Prop :=
  ∀ b c : Finset ℕ, Disjoint b c → ∀ I J : Finset ι,
    (∀ i ∈ I, owns b i ∧ X.length i ≠ 0) →
    (∀ j ∈ J, owns c j ∧ X.length j ≠ 0) →
    ∀ᶠ k in along, ∃ p q : Finset ℕ, Disjoint p q ∧
      (∀ i ∈ I, Based p (X.value k i)) ∧ (∀ j ∈ J, Based q (X.value k j))

theorem rational_independence (places : X.DisjointTests owns) :
    BoxTerms.Independent (BlockProgram.products (Series.ownCut owns)) X.series.target := by
  rintro ⟨m,a⟩ ⟨n,e⟩ _ ⟨⟨b,c,d,l,r⟩,rfl⟩
  obtain ⟨I,u,x⟩ := X.required owns a l
  obtain ⟨J,v,y⟩ := X.required owns e r
  refine tendsto_nhds_unique_of_eventuallyEq (rankLim X.series.stage (BlockProgram.matrix a e))
    ((rankLim X.series.stage a).mul (rankLim X.series.stage e)) ?_
  filter_upwards [places b c d I J u v,x,y] with k hk lk rk
  obtain ⟨p,q,z,s,t⟩ := hk
  exact cut_product (fun i : ι × ℚ => X.series.used k i.1) (fun i => i.2) h a e
    (b := fun _ => p) (c := fun _ => q) (fun _ => z) (lk p s) (rk q t)

theorem real_independence (places : X.DisjointTests owns) :
    BoxTerms.Independent (BlockProgram.products (Series.ownReal owns)) X.series.realRules :=
  X.series.real_independence owns (X.rational_independence owns places)

#print axioms live_radius
#print axioms used_local
#print axioms required
#print axioms rational_independence
#print axioms real_independence
end
end Graviterra.Passage.Family
