import TetraStereo.Combinatorics.PassageRadius

/-! # Simultaneous laws without ordinary convergence of the energies

Every bounded family has one limiting table realizing all metric
expressions. Its distances are computed from the original sequences.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication
open scoped NNReal
noncomputable section
namespace Family
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Family h ι)
local notation "E" => realized S
local notation "G" => realized X.series.target

theorem distance (a b : Formula ι) :
    Tendsto (fun k => sq (E) (a.run (E) (X.value k)) (b.run (E) (X.value k))) along
      (𝓝 (sq (G) (a.run (G) X.series.reading) (b.run (G) X.series.reading))) := by
  have u (c : Formula ι) := Formula.stable (E) X.fixed X.value X.almost c
  exact sq_perturb _ (cost_nonneg _ _ _) (X.series.formulaDistance a b) (u a) (u b)

theorem identity (a b : Formula ι) :
    a.run (G) X.series.reading = b.run (G) X.series.reading ↔
      Tendsto (fun k => sq (E) (a.run (E) (X.value k)) (b.run (E) (X.value k))) along (𝓝 0) := by
  rw [← sq_sep (G)]
  exact ⟨fun e => e ▸ X.distance a b, fun c => tendsto_nhds_unique (X.distance a b) c⟩

theorem ordinaryDistance (a b : Formula ι) {t : ℝ}
    (d : Tendsto (fun k => sq (E) (a.run (E) (X.value k)) (b.run (E) (X.value k)))
      atTop (𝓝 t)) :
    sq (G) (a.run (G) X.series.reading) (b.run (G) X.series.reading) = t :=
  tendsto_nhds_unique (X.distance a b) (d.mono_left refines)

theorem gaussian (a b : Formula ι) :
    IsGaussian (law (G) (a.run (G) X.series.reading) (b.run (G) X.series.reading)) :=
  X.series.formulaPair a b

theorem metric_limit (i j : ι) :
    letI := metric (E)
    letI := metric (G)
    Tendsto (fun k => dist (X.value k i) (X.value k j)) along
      (𝓝 (dist (X.series.reading i) (X.series.reading j))) :=
  (X.distance (.read i) (.read j)).sqrt

#print axioms distance
#print axioms identity
#print axioms ordinaryDistance
#print axioms gaussian
#print axioms metric_limit
end Family
end
end Graviterra.Passage
