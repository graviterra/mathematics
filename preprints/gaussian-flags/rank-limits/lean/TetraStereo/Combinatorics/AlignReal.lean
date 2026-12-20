import TetraStereo.Combinatorics.AlignSeries
import TetraStereo.Combinatorics.PassageReadings

/-! # Local rational codes for all closed real cuts

Approaching a threshold from below retains any mass at the boundary.
Every approximant is a single generator with the same support.
-/
namespace Graviterra.Passage.Series
open Filter Topology MeasureTheory RankForcing RankForcing.Table GridMetric Replication
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type} (X : Series h ι)
local notation "T" => Term.universal X.target
local notation "D" => Table.seqTable (Term.universal X.target)

private theorem close_code (i : ι) (t : ℝ) (p : ℕ → ℚ)
    (bounds : ∀ n, t-width n < (p n:ℝ) ∧ (p n:ℝ) < t) :
    (D).Approaches (fun n => (T).const (letter i (p n))) ((D).code ((X.reading i).cut t)) := by
  let A := X.reading i
  have l : Tendsto (fun n => (termRank X.target).r (A.cut (t-width n))) atTop
      (𝓝 ((termRank X.target).r (A.cut t))) := by
    simp_rw [xmass (realized X.target) A A]
    simpa only [one_mul] using closedTail (law (realized X.target) A A) measurable_fst t zero_lt_one
  intro ε he
  obtain ⟨k,e⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds (lt_add_of_pos_left _ he)))
  refine ⟨k,fun n hn => ?_⟩
  rw [← (D).byCodes,(D).realize_code]
  change (D).distance (interpret X.target (letter i (p n))) (A.cut t) < ε
  rw [← X.rational]
  have le := A.anti (bounds n).2.le
  change (D).distance (A.cut (p n)) (A.cut t) < ε
  rw [distance,inf_eq_right.mpr le,inf_eq_left.mpr le,sub_self,add_zero,sub_lt_iff_lt_add]
  exact ((termRank X.target).mono (A.anti (bounds n).1.le)).trans_lt (e n hn)

theorem real_code (i : ι) (t : ℝ) :
    ∃ x : (T).Seq 1, (D).realize x = (X.reading i).cut t ∧
      ∀ k, ∃ p : ℚ, x.val k = letter i p := by
  choose p bound using fun n => exists_rat_btwn (sub_lt_self t (width_pos n))
  have close := X.close_code i t p bound
  have stable : (D).Stable (fun n => (T).const (letter i (p n))) := by
    apply (D).transfer ((D).const ((D).code ((X.reading i).cut t))).property
    intro ε he
    obtain ⟨k,e⟩ := close ε he
    exact ⟨k,fun n hn => by rw [(D).dSym]; exact e n hn⟩
  have z : (T).Stable (fun n => letter i (p n)) := by
    simpa only [Stable,(T).constD] using stable
  let x : (T).Seq 1 := ⟨_,z⟩
  refine ⟨x,?_,fun k => ⟨p k,rfl⟩⟩
  rw [← (D).realize_code ((X.reading i).cut t)]
  exact le_antisymm ((D).orderClosed ((T).dense x) close (Eventually.of_forall fun _ => le_rfl))
    ((D).orderClosed close ((T).dense x) (Eventually.of_forall fun _ => le_rfl))

def realMark (i : ι × ℝ) := (X.real_code i.1 i.2).choose

theorem realizes (i : ι × ℝ) :
    (D).realize (X.realMark i) = (X.reading i.1).cut i.2 :=
  (X.real_code i.1 i.2).choose_spec.1

def realRules : Rules (ι × ℝ) :=
  Seed.read (D) (fun k => ((T).limConst _).trans (Term.universal_zero X.target k)) X.realMark

theorem real_gen (i : ι × ℝ) :
    X.realRules.r (.gen i) = (termRank X.target).r ((X.reading i.1).cut i.2) := by
  rw [← X.realizes]
  exact ((D).realize_size _).symm

variable (owns : Finset ℕ → ι → Prop)

def ownReal (b : Finset ℕ) (i : ι × ℝ) := owns b i.1

theorem real_supported {n : ℕ} {b : Finset ℕ} (a : Term (ι × ℝ) n)
    (ok : BlockProgram.onBlock (ownReal owns) b a) (k : ℕ) :
    BlockProgram.onBlock (ownCut owns) b (((D).run X.realMark a).val k) := by
  induction a with
  | zero | all => trivial
  | gen i =>
    obtain ⟨p,e⟩ := (X.real_code i.1 i.2).choose_spec.2 k
    change BlockProgram.onBlock (ownCut owns) b ((X.realMark i).val k)
    rw [realMark,e]
    exact ok
  | meet _ _ l r | join _ _ l r => exact ⟨l ok.1,r ok.2⟩
  | push _ _ v | pull _ _ v => exact v ok

/-- Rational matrix independence extends to the real cuts of the
same readings. This includes degenerate marginals and all arities. -/
theorem real_independence
    (ind : BoxTerms.Independent (BlockProgram.products (ownCut owns)) X.target) :
    BoxTerms.Independent (BlockProgram.products (ownReal owns)) X.realRules := by
  rintro ⟨m,a⟩ ⟨n,e⟩ _ ⟨⟨b,c,d,l,r⟩,rfl⟩
  change (D).r ((D).run X.realMark (BlockProgram.matrix a e)) =
    (D).r ((D).run X.realMark a) * (D).r ((D).run X.realMark e)
  rw [Seed.runBox]
  have z := BlockProgram.independentLimits ind ((D).run X.realMark a) ((D).run X.realMark e)
    (fun k => ⟨b,c,d,X.real_supported owns a l k,X.real_supported owns e r k⟩)
  exact z.2 _ z.1

#print axioms real_code
#print axioms realizes
#print axioms realRules
#print axioms real_gen
#print axioms real_supported
#print axioms real_independence
end
end Graviterra.Passage.Series
