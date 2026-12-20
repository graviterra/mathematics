import TetraStereo.Combinatorics.AlignReal
import TetraStereo.Combinatorics.TermReindex

/-! # Rational diagrams determine all real-cut matrix ranks

Use the same rational rounding from below in two diagrams. Closed cuts
retain any boundary mass, even for degenerate readings. No injectivity,
global ambient permutation, or atomlessness is required.
-/
namespace Graviterra.Passage.Series
open Filter Topology MeasureTheory RankForcing RankForcing.Table GridMetric Replication
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι κ : Type}
  (X : Series h ι) {n : ℕ}
local notation "T" => Term.universal X.target
local notation "D" => Table.seqTable (Term.universal X.target)

private theorem approach_mark (i : ι) (t : ℝ) (p : ℕ → ℚ)
    (lower : ∀ k, t-width k < (p k:ℝ) ∧ (p k:ℝ) ≤ t) :
    Tendsto (fun k => (D).d ((T).const (letter i (p k))) (X.realMark (i,t)))
      atTop (𝓝 0) := by
  let A := X.reading i
  have l : Tendsto (fun k => (termRank X.target).r (A.cut (t-width k))) atTop
      (𝓝 ((termRank X.target).r (A.cut t))) := by
    simp_rw [xmass (realized X.target) A A]
    simpa only [one_mul] using closedTail (law (realized X.target) A A) measurable_fst t zero_lt_one
  have z := l.sub (tendsto_const_nhds (x := (termRank X.target).r (A.cut t)))
  rw [sub_self] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun _ => (D).dLo _ _) (fun k => ?_)
  rw [← (D).byCodes,X.realizes]
  change (D).distance (interpret X.target (letter i (p k))) (A.cut t) ≤ _
  rw [← X.rational]
  have le := A.anti (lower k).2
  change (D).distance (A.cut (p k)) (A.cut t) ≤ _
  rw [distance,inf_eq_right.mpr le,inf_eq_left.mpr le,sub_self,add_zero]
  exact sub_le_sub ((termRank X.target).mono (A.anti (lower k).1.le)) le_rfl

private theorem const_run (f : κ → ι) (a : Term (κ × ℚ) n) :
    (D).run (fun i : κ × ℚ => (T).const (letter (f i.1) i.2)) a =
      (T).const (Term.reindex (Prod.map f id) a) := by
  induction a with
  | zero | all | gen => rfl
  | meet _ _ l r | join _ _ l r => rw [run,l,r]; rfl
  | push _ _ u | pull _ _ u => rw [run,u]; rfl

/-- Any common lower rounding recovers the real rank of an entire diagram. -/
theorem diagram_limit (f : κ → ι) (p : ℕ → ℝ → ℚ)
    (lower : ∀ k t, t-width k < (p k t:ℝ) ∧ (p k t:ℝ) ≤ t)
    (a : Term (κ × ℝ) n) :
    Tendsto (fun k => X.target.r (Term.reindex (Prod.map f id)
      (Term.reindex (Prod.map id (p k)) a))) atTop
      (𝓝 (X.realRules.r (Term.reindex (Prod.map f id) a))) := by
  let x := fun i : κ × ℚ => (T).const (letter (f i.1) i.2)
  let y := fun i : κ × ℝ => X.realMark (f i.1,i.2)
  have u := Table.transport (fun _ => D)
    (fun k i => x (Prod.map id (p k) i)) (fun _ => y)
    (fun i => X.approach_mark (f i.1) i.2 (fun k => p k i.2) (fun k => lower k i.2)) a
  have w := u.add (tendsto_const_nhds (x := (D).r ((D).run y a)))
  rw [zero_add] at w
  change Tendsto _ atTop (𝓝 ((D).r ((D).run X.realMark (Term.reindex (Prod.map f id) a))))
  rw [(D).run_reindex]
  apply w.congr'
  refine Eventually.of_forall fun k => ?_
  simp only [sub_add_cancel]
  rw [← (D).run_reindex x (Prod.map id (p k))]
  unfold x
  rw [X.const_run]
  exact (T).limConst _

/-- Equal rational ranks imply equal real ranks, in all arities. -/
theorem real_motion (f g : κ → ι)
    (m : ∀ {n} (a : Term (κ × ℚ) n),
      X.target.r (Term.reindex (Prod.map f id) a) = X.target.r (Term.reindex (Prod.map g id) a))
    (a : Term (κ × ℝ) n) :
    X.realRules.r (Term.reindex (Prod.map f id) a) =
      X.realRules.r (Term.reindex (Prod.map g id) a) := by
  choose p d using fun (k : ℕ) (t : ℝ) => exists_rat_btwn (sub_lt_self t (width_pos k))
  have e (k : ℕ) (t : ℝ) := And.intro (d k t).1 (d k t).2.le
  exact tendsto_nhds_unique_of_eventuallyEq (X.diagram_limit f p e a)
    (X.diagram_limit g p e a) (Eventually.of_forall fun k => m _)

#print axioms diagram_limit
#print axioms real_motion
end
end Graviterra.Passage.Series
