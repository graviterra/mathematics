import TetraStereo.Combinatorics.RectSeries

/-! # A metric criterion for recognizing a sum

Two distances to doubled endpoints detect additivity. In particular,
metric convergence to a sum can be recovered from an exact equation
in the selected limit. The converse uses only those same two distances.
-/
namespace Graviterra.Passage.Series
open Filter Topology RankForcing RankForcing.Table GridMetric Replication
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type} (X : Series h ι)
local notation "G" => realized S
local notation "H" => realized X.target

theorem doubledLimit (i j : ι) :
    Tendsto (fun k => sq (G) (X.value k i) (scale (G) 2 (X.value k j))) along
      (𝓝 (sq (H) (X.reading i) (scale (H) 2 (X.reading j)))) := by
  have two : (0:ℝ) ≤ 2 := by norm_num
  simp only [fun k => sq_symm (G) (X.value k i) (scale (G) 2 (X.value k j)),
    sq_symm (H) (X.reading i) (scale (H) 2 (X.reading j)),
    radial (G) _ _ 2 two,radial (H) _ _ 2 two]
  exact (((X.sqValueLimit j i).const_mul 2).add ((X.valueEnergy j).const_mul (2^2-2))).add
    ((X.valueEnergy i).const_mul (1-2))

private lemma gap_bound {L : Type*} [CompleteLattice L] {R : Rank L} (E : Geometry R)
    (P A B : Flag R) :
    sq E P (plus E A B) ≤
      (sq E P (scale E 2 A) + sq E P (scale E 2 B))/2 - sq E A B := by
  have hh : plus E A B = half E (scale E 2 A) (scale E 2 B) := by
    apply GridMetric.unique
    · rw [sq_symm,plus_left,scales_both E A B 2 (by norm_num)]; norm_num
    · rw [sq_symm,plus_right,scales_both E A B 2 (by norm_num)]; norm_num
  have z := cat E (scale E 2 A) (scale E 2 B) P
  rw [← hh,scales_both E A B 2 (by norm_num)] at z
  linarith only [z]

theorem readout_sum (i j t : ι) :
    X.reading t = plus (H) (X.reading i) (X.reading j) ↔
      Tendsto (fun k => sq (G) (X.value k t) (plus (G) (X.value k i) (X.value k j)))
        along (𝓝 0) := by
  constructor
  · intro eq
    have lim := (((X.doubledLimit t i).add (X.doubledLimit t j)).div_const 2).sub
      (X.sqValueLimit i j)
    rw [eq,plus_left,plus_right,add_self_div_two,sub_self] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => cost_nonneg _ _ _) (fun _ => gap_bound _ _ _ _)
  · intro lim
    have same (r : ι) :
        Tendsto (fun k => sq (G) (scale (G) 2 (X.value k r)) (scale (G) 2 (X.value k r)))
          along (𝓝 0) := by
      simp only [sq_same]; exact tendsto_const_nhds
    have a := sq_perturb (G) (cost_nonneg _ _ _) (X.doubledLimit t i) lim (same i)
    have b := sq_perturb (G) (cost_nonneg _ _ _) (X.doubledLimit t j) lim (same j)
    simp only [plus_left] at a
    simp only [plus_right] at b
    exact sum_forced _ _ _ _ (tendsto_nhds_unique a (X.sqValueLimit i j)).le
      (tendsto_nhds_unique b (X.sqValueLimit i j)).le

#print axioms doubledLimit
#print axioms readout_sum
end
end Graviterra.Passage.Series
