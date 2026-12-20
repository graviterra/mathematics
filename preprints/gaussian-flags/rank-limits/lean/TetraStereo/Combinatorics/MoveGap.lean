import TetraStereo.Combinatorics.MoveSyntax
import TetraStereo.Combinatorics.PassageSeries
import TetraStereo.Combinatorics.RectMetric

/-! # Vanishing rank gaps under asymptotic relabeling

Both flags can change at every stage. A positive limiting variance
controls all thresholds simultaneously. At zero the raw values can
be nonzero at every stage. The corrected cuts agree exactly there.
-/
namespace Graviterra.Passage.Series
open Filter Topology RankForcing RankForcing.Table GridMetric AlphabetPlacement Alphabet
open scoped NNReal
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type} (X : Series h ι)
  {L : Filter ℕ} [L.NeBot] (tends : L ≤ atTop) {i j : ι} {σ : ℕ → Term.rankPermutations S}
local notation "G" => realized S

def Moves (L : Filter ℕ) (σ : ℕ → Term.rankPermutations S) (i j : ι) : Prop :=
  Tendsto (fun k => sq (G) (X.value k j) (act (σ k) (X.value k i))) L (𝓝 0)

include tends in
theorem move_variance (move : X.Moves L σ i j) : X.var i = X.var j := by
  have l : Tendsto (fun k => sq (G) (act (σ k) (X.value k i)) (origin (G))) L
      (𝓝 (X.var i : ℝ)) := by
    apply ((X.conv i).mono_left tends).congr'
    refine Eventually.of_forall fun k => ?_
    have e := (rigid (σ k)).iso (X.value k i) (origin (G))
    rw [(show act (σ k) (origin (G)) = origin (G) from (rigid (σ k)).zero)] at e
    exact e.symm
  have r : Tendsto (fun _ : ℕ => sq (G) (origin (G)) (origin (G))) L (𝓝 0) := by
    rw [sq_same]
    exact tendsto_const_nhds
  exact NNReal.eq (tendsto_nhds_unique l
    (sq_perturb (G) (X.var j).coe_nonneg ((X.conv j).mono_left tends) move r))

open Real in
include tends in
theorem move_uniform (move : X.Moves L σ i j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in L, ∀ t, cutGap (X.used k j) (act (σ k) (X.used k i)) t < ε := by
  have eq := X.move_variance tends move
  by_cases z : X.var j = 0
  · exact Eventually.of_forall fun k t => by
      simp [used,z,eq,(show act (σ k) (origin (G)) = origin (G) from (rigid (σ k)).zero),cutGap,two_mul,he]
  have pos : 0 < (X.var j:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero z)
  let b := (X.var j : ℝ) / 2
  let K : ℝ := 2 * (√(2 * π * b))⁻¹ + 2 * 1 * 1^2
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt).const_mul K
  rw [mul_zero] at lim
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds he)).exists
  have δ : 0 < 2 * 1 * 1^2 / √((2^m:ℕ):ℝ) := by positivity
  filter_upwards [((X.varianceLimit j).mono_left tends).eventually (lt_mem_nhds (half_lt_self pos)),
    move.eventually (gt_mem_nhds δ)] with k hk sk
  have q : sq (G) (X.used k j) (act (σ k) (X.used k i)) < 2 * 1 * 1^2 / √((2^m:ℕ):ℝ) := by
    rwa [X.active _ z,X.active _ (by rwa [eq] : X.var i ≠ 0)]
  exact fun t => (gaussianGap (G) _ _ (V := 1) (T := 1) (k := m) (half_pos pos)
    (le_of_lt hk) (X.law1 k j) q.le t).trans_lt hm

include tends in
theorem move_gap (move : X.Moves L σ i j) (t : ℕ → ℝ) :
    Tendsto (fun k => cutGap (X.used k j) (act (σ k) (X.used k i)) (t k)) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [X.move_uniform tends move he] with k e
  rw [Real.dist_eq,sub_zero,← cut_code_gap,abs_of_nonneg ((Term.universal S).seqTable.dLo _ _),
    cut_code_gap]
  exact e _

#print axioms move_variance
#print axioms move_uniform
#print axioms move_gap
end
end Graviterra.Passage.Series
