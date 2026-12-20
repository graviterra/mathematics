import TetraStereo.Combinatorics.GridMetricSpace
import TetraStereo.Combinatorics.SignedPairs

/-! # The metric on the signed selection itself -/
namespace Graviterra.GridMetric
open MeasureTheory Set Replication RankForcing RankForcing.Table
noncomputable section

variable {Λ : Type} (R : Term.Rules Λ Term.Valid)

/-- Every selected rule table already has all geometric hypotheses. -/
def realized : Geometry (termRank R) where
  strict := (Term.universal R).seqTable.sizeStrict
  down := (Term.universal R).descending
  top := by
    change (Term.universal R).seqTable.size (⊤ : (Term.universal R).seqTable.family 1) = 1
    rw [sizeTop]; norm_num
  bot := (Term.universal R).seqTable.sizeBot fun k =>
    ((Term.universal R).limConst _).trans (Term.universal_zero R k)

variable {R} (σ : Term.rankPermutations R)
def act (A : Flag (termRank R)) : Flag (termRank R) where
  cut t := RankAction.orderIso σ 1 (A.cut t)
  anti := (RankAction.orderIso σ 1).monotone.comp_antitone A.anti
  marginal := by
    obtain ⟨α,p,i,h⟩ := A.marginal
    exact ⟨α,p,i,fun t => (RankAction.size σ _).trans (h t)⟩

lemma act_law (A B : Flag (termRank R)) :
    law (realized R) (act σ A) (act σ B) = law (realized R) A B := by
  apply law_unique
  intro p q
  change (termRank R).r (RankAction.orderIso σ 1 (A.cut p) ⊓
    RankAction.orderIso σ 1 (B.cut q)) = _
  rw [← map_inf]
  exact (RankAction.size σ _).trans (joint (realized R) A B p q)

theorem rigid : (cone (realized R)).Rigid (act σ) where
  zero := by
    apply Flag.ext
    intro t
    change RankAction.orderIso σ 1 (if t ≤ 0 then ⊤ else ⊥) = if t ≤ 0 then ⊤ else ⊥
    split <;> simp
  iso A B := by
    change sq (realized R) (act σ A) (act σ B) = sq (realized R) A B
    rw [sq,sq,act_law]

theorem act_add (A B : Flag (termRank R)) :
    act σ (plus (realized R) A B) = plus (realized R) (act σ A) (act σ B) := by
  rw [← coneSum,← coneSum]
  exact (rigid σ).sum _ _

theorem act_one (A : Flag (termRank R)) : act 1 A = A :=
  Flag.ext fun _ => RankAction.act_one _

theorem act_mul (τ : Term.rankPermutations R) (A : Flag (termRank R)) :
    act (σ * τ) A = act σ (act τ A) :=
  Flag.ext fun _ => RankAction.act_mul _ _ _

open SignedOrbit SignedSelection ProbabilityTheory
variable {S : Rules} (h : Output S)

include h in
private lemma pairFlag (l : Label) : ∃ μ : Measure Plane, IsProbabilityMeasure μ ∧
    MemLp Prod.fst 2 μ ∧ Matches S (pair l l) μ := by
  haveI : IsProbabilityMeasure std := by unfold std; infer_instance
  have m := marginalPair h l l
  obtain ⟨μ,p,f,g,j⟩ := coupleTerms m
  have ih : MemLp id 2 std := memLp_id_gaussianReal' 2 (by simp)
  have fa : MemLp (id : ℝ → ℝ) 2 (μ.map Prod.fst) := f.symm ▸ ih
  exact ⟨μ,p,fa.comp_of_map measurable_fst.aemeasurable,withJoint m f g j⟩

def primitiveFlag (l : Label) : Flag (termRank S) := by
  let μ := (pairFlag h l).choose
  haveI p := (pairFlag h l).choose_spec.1
  have i := (pairFlag h l).choose_spec.2.1
  have m := (pairFlag h l).choose_spec.2.2
  exact ofScore (termRank S) (actual m).X (actual m).xanti Prod.fst measurable_fst i
    (actual m).xmass


theorem primitiveCut (l : Label) (p : ℚ) :
    (primitiveFlag h l).cut p = interpret S (axis l p) := by
  haveI := (pairFlag h l).choose_spec.1
  exact onX (pairFlag h l).choose_spec.2.2 p

theorem primitiveAct (g : Perm) (l : Label) :
    act (R := S) ⟨rename g,h.action g⟩ (primitiveFlag h l) = primitiveFlag h (rename g l) := by
  apply Flag.ext
  intro t
  change RankAction.orderIso (R := S) ⟨rename g,h.action g⟩ 1
    (extendQ (fun p => interpret S (axis l p)) t) =
    extendQ (fun p => interpret S (axis (rename g l) p)) t
  rw [RankAction.onRealCut]
  simp_rw [RankAction.onTerm]
  rfl

include h in
theorem selectedLaw (j : Pairs S) (l k : Label) :
    IsGaussian (law (realized S) (primitiveFlag h l) (primitiveFlag h k)) ∧
    (law (realized S) (primitiveFlag h l) (primitiveFlag h k)).map Prod.fst = std ∧
    (law (realized S) (primitiveFlag h l) (primitiveFlag h k)).map Prod.snd = std := by
  obtain ⟨μ,ga,x,y,m⟩ := j l k
  have eq : law (realized S) (primitiveFlag h l) (primitiveFlag h k) = μ :=
    law_unique _ _ _ (actual m).joint
  rw [eq]
  exact ⟨ga,x,y⟩

/-- The finite-mesh median sits below the cut of the metric triple sum.
Equality of their ranks suffices for equality of the actual subspaces. -/
def wire (g : Perm) (i : ℕ) (s : Bool) := primitiveFlag h (rename g (mark i s 0))

def total (s : Bool) (g : Perm) :=
  plus (realized S) (wire h g 0 s) (plus (realized S) (wire h g 1 s) (wire h g 2 s))

theorem wireCut (g : Perm) (i : ℕ) (s : Bool) (p : ℚ) :
    (wire h g i s).cut p = interpret S (cut g i s p) := primitiveCut h _ _

theorem le_plus {A B : Flag (termRank S)} {a p q : ℝ} (e : a ≤ p+q) :
    A.cut p ⊓ B.cut q ≤ (plus (realized S) A B).cut a :=
  (inf_le_inf_left _ (B.anti (show a-p ≤ q by linarith))).trans
    (sumCut_lower A.anti B.anti _ _)

theorem median_le (g : Perm) (s : Bool) :
    median S s g ≤ (total h s g).cut 0 := by
  refine iSup_le fun p => iSup_le fun q => iSup_le fun r => iSup_le fun e => ?_
  rw [← wireCut h, ← wireCut h, ← wireCut h]
  refine (inf_le_inf_left _ (le_plus (a := (q:ℝ)+r) le_rfl)).trans (le_plus ?_)
  rw [← add_assoc]
  exact_mod_cast e

theorem total_transport (s : Bool) (g : Perm) :
    act (R := S) ⟨rename g,h.action g⟩ (total h s 1) = total h s g := by
  unfold total wire
  rw [act_add,act_add,primitiveAct,primitiveAct,primitiveAct]
  simp

theorem exact_gate (s : Bool) (bound : (termRank S).r ((total h s 1).cut 0) ≤ 1/2) :
    (total h s 1).cut 0 = (total h s gate).cut 0 := by
  have e : (termRank S).r ((total h s gate).cut 0) ≤ 1/2 := by
    rw [← total_transport h s gate]
    exact (RankAction.size (R := S) ⟨rename gate,h.action gate⟩ _).le.trans bound
  have force (U) (le : median S s 1 ⊓ median S s gate ≤ U) (b : (termRank S).r U ≤ 1/2) :
      median S s 1 ⊓ median S s gate = U := by
    by_contra ne
    exact ((realized S).strict (lt_of_le_of_ne le ne)).not_ge (b.trans (h.both s).ge)
  exact (force _ (inf_le_left.trans (median_le h 1 s)) bound).symm.trans
    (force _ (inf_le_right.trans (median_le h gate s)) e)

#print axioms primitiveCut
#print axioms primitiveAct
#print axioms selectedLaw
#print axioms median_le
#print axioms exact_gate

#print axioms realized
#print axioms rigid
#print axioms act_add

end
end Graviterra.GridMetric

