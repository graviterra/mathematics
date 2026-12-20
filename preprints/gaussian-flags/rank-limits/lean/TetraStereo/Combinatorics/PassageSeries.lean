import TetraStereo.Combinatorics.PassageNormal
import TetraStereo.Combinatorics.AlignRules

/-! # A single placement per stage suffices

No fixed support across stages, and no common rate of convergence over i.
At limiting variance zero we use the origin at every stage, since the
closed median of a shrinking centered normal need not tend to the top.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section

structure Series {S : SignedSelection.Rules} (h : SignedSelection.Output S) (ι : Type) where
  value : ℕ → ι → Flag (termRank S)
  mem : ∀ k i, value k i ∈ generatedHull h
  var : ι → ℝ≥0
  conv : ∀ i, Tendsto (fun k => sq (realized S) (value k i) (origin (realized S)))
    atTop (𝓝 (var i : ℝ))

namespace Series
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι)

local notation "G" => realized S

def used (k : ℕ) (i : ι) := if X.var i = 0 then origin (G) else X.value k i

lemma active (k : ℕ) {i : ι} (e : X.var i ≠ 0) : X.used k i = X.value k i := if_neg e

lemma inside (k : ℕ) (i : ι) : X.used k i ∈ generatedHull h := by
  unfold used
  split
  · exact Generated.zero.mem_hull
  · exact X.mem _ _

def sigma (k : ℕ) (i : ι) := (sq (G) (X.used k i) (origin (G))).toNNReal

lemma law1 (k : ℕ) (i : ι) : Normal (X.used k i) (X.sigma k i) :=
  normal_of_centered (hullCenter (X.inside k i)) (hullGaussian (X.inside k i) (X.inside k i))

lemma vanishes (k : ℕ) {i : ι} (e : X.var i = 0) : X.sigma k i = 0 := by
  unfold sigma used
  rw [if_pos e,(sq_sep _ _ _).mpr rfl,Real.toNNReal_zero]

lemma varianceLimit (i : ι) :
    Tendsto (fun k => (X.sigma k i : ℝ)) atTop (𝓝 (X.var i : ℝ)) := by
  by_cases e : X.var i = 0
  · simp only [X.vanishes _ e,e]
    exact tendsto_const_nhds
  apply (X.conv i).congr'
  exact Eventually.of_forall fun k => by
    dsimp only
    rw [← gaussianEnergy (G) _ (X.law1 k i),X.active k e]

def stage (k : ℕ) : Rules (ι × ℚ) :=
  cutRules S (fun a => X.used k a.1) (fun a => a.2)

def target := table X.stage

def letter (i : ι) (p : ℚ) : Term (ι × ℚ) 1 := .gen (i,p)

lemma marginal (i : ι) (p : ℚ) :
    X.target.r (letter i p) = (gaussianReal 0 (X.var i)).real (Set.Ici p) := by
  apply ordinary
  change Tendsto (fun k => (termRank S).r ((X.used k i).cut p)) _ _
  simp_rw [X.law1 _ _ _]
  exact normal_tail (X.varianceLimit i) p fun e _ => Eventually.of_forall fun k => X.vanishes k e

def qcut (i : ι) (p : ℚ) := interpret X.target (letter i p)

lemma decreasing (i : ι) : Antitone (X.qcut i) := by
  intro p q le
  apply (interpretLe _ _ _).mpr
  apply sub_eq_zero.mpr
  refine tendsto_nhds_unique_of_eventuallyEq (rankLim X.stage (letter i q))
    (rankLim X.stage (.meet (letter i q) (letter i p))) (Eventually.of_forall fun k => ?_)
  dsimp only [stage,letter]
  rw [cut_meet,cut_gen]
  exact (congrArg (termRank S).r
    (inf_eq_left.mpr ((X.used k i).anti (Rat.cast_le.mpr le)))).symm

#print axioms inside
#print axioms varianceLimit
#print axioms marginal
#print axioms decreasing
end Series
end
end Graviterra.Passage
