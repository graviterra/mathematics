import TetraStereo.Combinatorics.PassageTracks
import TetraStereo.Combinatorics.RectSeries

/-! # From approximate finite identities to exact identities

The final comparison is one-sided. No intermediate encoding of a
sum as a path, and no limits of intermediate variances, are needed.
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

theorem cover {Y : ℕ → Flag (termRank S)} (i : ι)
    (close : Tendsto (fun k => sq (E) (Y k) (X.used k i)) along (𝓝 0))
    {p : ℝ} {q : ℚ} (d : (q:ℝ) < p) :
    X.envelope (fun k => (Y k).cut p) ≤ (X.reading i).cut q := by
  rw [X.rational]
  apply sSup_le
  rintro _ ⟨a,rfl,m⟩
  rw [interpretLe]
  have lim := (X.eval_rank a).sub (X.eval_rank (.meet a (letter i q)))
  apply le_antisymm
  · have u := close.div_const ((p-q)^2)
    rw [zero_div] at u
    apply le_of_tendsto_of_tendsto lim u
    filter_upwards [m] with k hk
    rw [eval_meet,show X.eval k (letter i q) = (X.used k i).cut q from (D).realize_code _]
    exact separated (E) (Y k) (X.used k i) d hk
  apply ge_of_tendsto lim
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [eval_meet]
  exact sub_nonneg.mpr ((termRank S).mono inf_le_left)

variable {X} {A : Flag (termRank X.target)} {Y : ℕ → Flag (termRank S)}

theorem Tracks.identify (a : X.Tracks A Y) (i : ι)
    (close : Tendsto (fun k => sq (E) (Y k) (X.used k i)) along (𝓝 0)) :
    A = X.reading i := by
  refine equal_of_order (G) A _ (a.1.trans (X.center i).symm) ?_
  intro p q e
  obtain ⟨s,l,r⟩ := exists_between (show (q:ℝ) < p from Rat.cast_lt.mpr e)
  exact (a.2 _ _ r).trans (X.cover i close l)

theorem Tracks.identify_value (a : X.Tracks A Y) (i : ι)
    (close : Tendsto (fun k => sq (E) (Y k) (X.value k i)) along (𝓝 0)) :
    A = X.reading i := by
  apply a.identify i
  refine sq_perturb (E) le_rfl close ?_ ?_
  · simp only [sq_same]
    exact tendsto_const_nhds
  simpa only [fun k => sq_symm (E) (X.value k i) (X.used k i)] using
    ((X.originReplacement i).mono_left refines : Tendsto _ along _)

#print axioms cover
#print axioms Tracks.identify
#print axioms Tracks.identify_value
end Series
end
end Graviterra.Passage
