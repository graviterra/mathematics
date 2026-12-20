import TetraStereo.Combinatorics.AlignReal

/-! # Every real-threshold matrix test commutes with passage

The real cut rank computed inside the rationally generated limit equals
the selected limit of the corrected real-cut ranks. No regularity of
joint laws, and no common rate across columns, is used.
-/
namespace Graviterra.Passage.Series
open Filter Topology RankForcing RankForcing.Table GridMetric
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type} (X : Series h ι)
  {n : ℕ}
local notation "D" => Table.seqTable (Term.universal S)
local notation "T" => Term.universal X.target

def realStage (k : ℕ) : Rules (ι × ℝ) :=
  cutRules S (fun i => X.used k i.1) Prod.snd

theorem real_marginal (i : ι × ℝ) :
    Tendsto (fun k => (X.realStage k).r (.gen i)) atTop (𝓝 (X.realRules.r (.gen i))) := by
  rw [X.real_gen,X.mass]
  change Tendsto (fun k => (termRank S).r ((X.used k i.1).cut i.2)) _ _
  simp_rw [X.law1 _ _ _]
  exact normal_tail (X.varianceLimit i.1) i.2 fun e _ => Eventually.of_forall fun k => X.vanishes k e

private theorem cost_continuous {L : Filter ℕ} (x : ℕ → ι → ℝ) (y : ι → ℝ)
    (h : ∀ i, Tendsto (fun j => x j i) L (𝓝 (y i))) (a : Term ι n) :
    Tendsto (fun j => Table.cost (x j) a) L (𝓝 (Table.cost y a)) := by
  induction a with
  | all | zero => exact tendsto_const_nhds
  | gen i => exact h i
  | meet _ _ l r | join _ _ l r => exact l.add r
  | push _ _ u | pull _ _ u => exact u

private def rationalCode (k : ℕ) (i : ι × ℚ) := (D).code ((X.used k i.1).cut i.2)
private def realCode (k : ℕ) (i : ι × ℝ) := (D).code ((X.used k i.1).cut i.2)
private def approximate (j : ℕ) (a : Term (ι × ℝ) n) :=
  ((T).seqTable.run X.realMark a).val j

private theorem substitute (k j : ℕ) (a : Term (ι × ℝ) n) :
    (D).run (X.rationalCode k) (X.approximate j a) =
      (D).run (fun i => (D).run (X.rationalCode k) ((X.realMark i).val j)) a := by
  induction a with
  | zero | all | gen => rfl
  | meet _ _ l r => exact congrArg₂ (D).meet l r
  | join _ _ l r => exact congrArg₂ (D).join l r
  | push z _ u => exact congrArg ((D).push z) u
  | pull z _ u => exact congrArg ((D).pull z) u

private theorem step_budget (k j : ℕ) (a : Term (ι × ℝ) n) :
    dist ((X.realStage k).r a) ((X.stage k).r (X.approximate j a)) ≤
      Table.cost (fun i => dist ((X.realStage k).r (.gen i))
        ((X.stage k).r ((X.realMark i).val j))) a := by
  rw [Real.dist_eq]
  change |(D).r ((D).run (X.realCode k) a) -
      (D).r ((D).run (X.rationalCode k) (X.approximate j a))| ≤ _
  rw [X.substitute]
  refine ((D).rBound _ _).trans ((D).budget (X.realCode k) _ _ (fun i => ?_) a)
  obtain ⟨p,z⟩ := (X.real_code i.1 i.2).choose_spec.2 j
  rw [realMark,z,Real.dist_eq]
  let A := X.used k i.1
  change (D).d ((D).code (A.cut i.2)) ((D).code (A.cut p)) ≤
    |(D).r ((D).code (A.cut i.2)) - (D).r ((D).code (A.cut p))|
  rcases le_total (p:ℝ) i.2 with u|u
  · rw [(D).nested ((D).codeLe (A.anti u))]
    rw [← neg_sub]
    exact neg_le_abs _
  rw [(D).dSym,(D).nested ((D).codeLe (A.anti u))]
  exact le_abs_self _

theorem real_passage (a : Term (ι × ℝ) n) :
    Tendsto (fun k => (X.realStage k).r a) along (𝓝 (X.realRules.r a)) := by
  let c := (table X.realStage).r a
  have p (j : ℕ) :
      dist c (X.target.r (X.approximate j a)) ≤ Table.cost
        (fun i => dist (X.realRules.r (.gen i)) (X.target.r ((X.realMark i).val j))) a := by
    refine le_of_tendsto_of_tendsto
      ((rankLim X.realStage a).dist (rankLim X.stage (X.approximate j a)))
      (cost_continuous (fun k i => dist ((X.realStage k).r (.gen i))
        ((X.stage k).r ((X.realMark i).val j))) _ (fun i =>
          ((X.real_marginal i).mono_left refines).dist (rankLim X.stage _)) a)
      (Eventually.of_forall fun k => X.step_budget k j a)
  have z := cost_limit (fun j i => dist (X.realRules.r (.gen i))
      (X.target.r ((X.realMark i).val j)))
    (fun i => by
      simpa only [dist_self] using (tendsto_const_nhds (x := X.realRules.r (.gen i))).dist
        (show Tendsto _ atTop (𝓝 (X.realRules.r (.gen i))) from (T).limR_spec (X.realMark i))) a
  have le : dist c (X.realRules.r a) ≤ 0 :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := c)).dist
      ((T).limR_spec ((T).seqTable.run X.realMark a))) z (Eventually.of_forall p)
  rw [← dist_eq_zero.mp (le_antisymm le dist_nonneg)]
  exact rankLim X.realStage a

/-- A term-specific joint placement upgrades the common-filter limit to
an ordinary one with a geometric error bound in the actual limit geometry. -/
theorem real_ordinary (a : Term (ι × ℝ) n)
    (F G : ℕ → (ι × ℝ) → Flag (termRank S))
    (aligned : AlignedAt S X.realStage F G Prod.snd a)
    (bound : OnLeaves (ColumnBound S F G Prod.snd) a) :
    Tendsto (fun k => (X.realStage k).r a) atTop (𝓝 (X.realRules.r a)) ∧
      ∃ C : ℝ, ∀ᶠ k in atTop, dist ((X.realStage k).r a) (X.realRules.r a) ≤
        C * Alphabet.rate^k / (1-Alphabet.rate) := by
  obtain ⟨r,C,l,p⟩ := aligned_error S X.realStage F G Prod.snd a aligned bound
  rw [tendsto_nhds_unique (X.real_passage a) (l.mono_left refines)]
  exact ⟨l,C,p⟩

#print axioms real_marginal
#print axioms real_passage
#print axioms real_ordinary
end
end Graviterra.Passage.Series
