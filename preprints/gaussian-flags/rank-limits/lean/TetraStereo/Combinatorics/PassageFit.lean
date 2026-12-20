import TetraStereo.Combinatorics.PassageBound
import TetraStereo.Combinatorics.RectGeneralTail
import TetraStereo.Combinatorics.DerivedNormal

/-! # Matching all real cuts of a derived expression

For positive variance the one-sided envelope bound loses nothing.
At zero energy a separate origin representative supplies the median.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section
open Set
namespace Series
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι)
local notation "D" => Table.seqTable (Term.universal S)
local notation "G" => realized X.target
local notation "E" => realized S
local notation "R₀" => termRank S
local notation "R₁" => termRank X.target
local notation "F" => Table.seqTable (Term.universal X.target)

structure Fit (A : Flag (termRank X.target)) (Y : ℕ → Flag (termRank S)) : Prop where
  track : X.Tracks A Y
  member : ∀ k, Y k ∈ generatedHull h
  normal : NormalAt (G) A
  limit : Tendsto (fun k => sq (E) (Y k) (origin (E))) along (𝓝 (sq (G) A (origin (G))))

lemma fit_basic (i : ι) : X.Fit (X.reading i) (fun k => X.used k i) :=
  ⟨X.basic i,fun k => X.inside k i,NormalAt.of_marginal (X.mass i),X.usedEnergy i⟩

lemma fit_zero : X.Fit (origin (G)) (fun _ => origin (E)) := by
  refine ⟨X.zero,fun _ => Generated.zero.mem_hull,normal_origin _,?_⟩
  simp only [sq_same]
  exact tendsto_const_nhds

variable {X} {A B : Flag (termRank X.target)} {Y Z : ℕ → Flag (termRank S)}

lemma Fit.active_cut (a : X.Fit A Y) (v : A ≠ origin (G)) (t : ℝ) :
    X.MatchesCut (A.cut t) (fun k => (Y k).cut t) := by
  let w := (sq (G) A (origin (G))).toNNReal
  have ne : w ≠ 0 := by
    intro z
    apply v
    apply (sq_sep _ _ _).mp
    exact (Real.coe_toNNReal _ (cost_nonneg _ _ _)).symm.trans
      ((congrArg (fun x : ℝ≥0 => (x:ℝ)) z).trans NNReal.coe_zero)
  constructor
  · haveI : NoAtoms (gaussianReal 0 w) := noAtoms_gaussianReal ne
    have l : Tendsto (fun n => (R₁).r (A.cut (t + width n))) atTop
        (𝓝 ((R₁).r (A.cut t))) := by
      simp only [a.normal _]
      have m := fromAbove (gaussianReal 0 w) t
      rw [measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 w) (a := t))] at m
      exact m
    let U := X.envelope (fun k => (Y k).cut t)
    suffices eq : A.cut t ⊓ U = A.cut t from inf_eq_left.mp eq
    by_contra e
    apply ((G).strict (lt_of_le_of_ne inf_le_left e)).not_ge
    apply le_of_tendsto' l
    exact fun n => (R₁).mono (le_inf (A.anti (le_add_of_nonneg_right (width_pos n).le))
      (a.track.2 _ _ (lt_add_of_pos_right t (width_pos n))))
  rw [a.normal t]
  have c : Tendsto (fun k => sq (E) (Y k) (origin (E))) along (𝓝 (w:ℝ)) := by
    rw [show (w:ℝ) = _ from Real.coe_toNNReal _ (cost_nonneg (G) A (origin (G)))]
    exact a.limit
  exact hull_tail_filter a.member c t (.inl ne)

def adjust (A : Flag (termRank X.target)) (Y : ℕ → Flag (termRank S)) : ℕ → Flag (termRank S) := by
  classical
  exact if A = origin (G) then fun _ => origin (E) else Y

lemma Fit.cut (a : X.Fit A Y) (t : ℝ) :
    X.MatchesCut (A.cut t) (fun k => (adjust (X := X) A Y k).cut t) := by
  classical
  by_cases e : A = origin (G)
  · subst A
    simp only [adjust]
    constructor
    · change (if t ≤ 0 then ⊤ else ⊥ : (F).family 1) ≤ _
      split
      next h =>
        refine le_sSup ⟨.all 1,Subtype.ext ((Term.universal X.target).seqTable.representation.top _),
          Eventually.of_forall fun k => ?_⟩
        change _ ≤ (if t ≤ 0 then ⊤ else ⊥ : (D).family 1)
        rw [if_pos h]
        exact le_top
      exact bot_le
    change Tendsto (fun _ : ℕ => (R₀).r (if t ≤ 0 then ⊤ else ⊥)) along
      (𝓝 ((R₁).r (if t ≤ 0 then ⊤ else ⊥)))
    by_cases e : t ≤ 0 <;> simp [e,(E).top,(E).bot,(G).top,(G).bot]
  simpa only [adjust,if_neg e] using a.active_cut e t

#print axioms fit_basic
#print axioms fit_zero
#print axioms Fit.active_cut
#print axioms Fit.cut
end Series
end
end Graviterra.Passage
