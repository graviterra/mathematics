import TetraStereo.Combinatorics.PassageEnvelope

/-! # Arbitrarily nested metric sums commute with passage

Only strict threshold comparisons are propagated. In particular, no
variance or non-atomicity is needed for any intermediate expression.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section
namespace Series
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι)
local notation "D" => Table.seqTable (Term.universal S)
local notation "G" => realized X.target
local notation "E" => realized S

def Tracks (A : Flag (termRank X.target)) (Y : ℕ → Flag (termRank S)) :=
  average A = 0 ∧ ∀ r s : ℝ, s < r → A.cut r ≤ X.envelope (fun k => (Y k).cut s)

theorem basic (i : ι) : X.Tracks (X.reading i) (fun k => X.used k i) := by
  refine ⟨X.center i,fun r s e => ?_⟩
  obtain ⟨p,u,v⟩ := exists_rat_btwn e
  refine ((X.reading i).anti v.le).trans ?_
  rw [X.rational]
  refine le_sSup ⟨letter i p,rfl,Eventually.of_forall fun k => ?_⟩
  exact ((D).realize_code _).trans_le ((X.used k i).anti u.le)

theorem zero : X.Tracks (origin (G)) (fun _ => origin (E)) := by
  refine ⟨?_,fun r s e => ?_⟩
  · rw [average_real (origin (G)) (μ := Measure.dirac (0:ℝ)) (x := fun _ => (0:ℝ))
      measurable_const (memLp_const 0) (fun p => ?_)]
    · simp
    change (termRank X.target).r (if p ≤ 0 then ⊤ else ⊥) = _
    by_cases h : p ≤ 0 <;> simp [h,(G).top,(G).bot]
  change (if r ≤ 0 then ⊤ else ⊥ : (Term.universal X.target).seqTable.family 1) ≤ _
  split
  next h =>
    refine le_sSup ⟨.all 1,Subtype.ext ((Term.universal X.target).seqTable.representation.top _),
      Eventually.of_forall fun k => ?_⟩
    change _ ≤ (if s ≤ 0 then ⊤ else ⊥ : (D).family 1)
    rw [if_pos (e.le.trans h)]
    exact le_top
  exact bot_le

variable {X} {A B : Flag (termRank X.target)} {Y Z : ℕ → Flag (termRank S)}

theorem Tracks.scaleBy (a : X.Tracks A Y) (c : ℝ) (h : 0 ≤ c) :
    X.Tracks (scale (G) c A) (fun k => scale (E) c (Y k)) := by
  rcases h.eq_or_lt with e|hc
  · simp only [← e,scale,lt_self_iff_false,dif_neg,not_false_eq_true]
    exact X.zero
  refine ⟨?_,fun r s d => ?_⟩
  · have f : average (scale (G) c A) = c * average A := by
      rw [average_real A measurable_fst (leftLp (G) A A) (xmass (G) A A),← integral_const_mul]
      apply average_real _ (by fun_prop) ((leftLp (G) A A).const_mul c)
      intro p
      rw [scaledCut _ _ hc,xmass (G) A A]
      simp only [div_le_iff₀' hc]
    rw [f,a.1,mul_zero]
  simp only [scaledCut _ _ hc]
  exact a.2 _ _ (div_lt_div_of_pos_right d hc)

theorem Tracks.add (a : X.Tracks A Y) (b : X.Tracks B Z) :
    X.Tracks (plus (G) A B) (fun k => plus (E) (Y k) (Z k)) := by
  refine ⟨by rw [average_add,a.1,b.1,zero_add],fun r s d => ?_⟩
  obtain ⟨n,h⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (sub_pos.mpr d))).exists
  change width n < r-s at h
  change sumCut A.cut B.cut r ≤ _
  refine iInf_le_of_le n (iSup_le fun p => iSup_le fun q => iSup_le fun m => ?_)
  let u := ((p:ℝ) + s - q)/2
  have l : u < (p:ℝ) := by unfold u; linarith only [h,m]
  have w : s-u < (q:ℝ) := by unfold u; linarith only [h,m]
  exact (inf_le_inf (a.2 _ _ l) (b.2 _ _ w)).trans
    ((X.meet _ _).trans (X.mono fun k => sumCut_lower (Y k).anti (Z k).anti s u))

#print axioms basic
#print axioms zero
#print axioms Tracks.scaleBy
#print axioms Tracks.add
end Series
end
end Graviterra.Passage
