import TetraStereo.Combinatorics.PassageAll
import TetraStereo.Combinatorics.CompleteRange

/-! # Completeness for all trajectories, including restricted ones

Every point in the metric closure of any chosen family has a
bounded representative. We need no ambient completeness assumption.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication
open scoped NNReal
noncomputable section

variable {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "E" => realized S
local notation "X" => universeOf h
local notation "G" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

theorem complete_image (h : SignedSelection.Output S) :
    letI := GridMetric.metric (realized (universeOf h).series.target)
    CompleteSpace (Set.range (universeOf h).series.reading) := by
  letI := GridMetric.metric (E)
  letI := GridMetric.metric (realized (universeOf h).series.target)
  exact complete_realized_range (origin (E)) (generatedHull h) Sample.atStage
    (universeOf h).series.reading (fun i => i.member) (fun i => i.bounded)
    (fun f m b => ⟨⟨f,m,b⟩,rfl⟩) (universeOf h).metric_limit

def generatedBy (D : Set (Sample h)) :=
  letI := GridMetric.metric (G)
  closure (readout '' D)

theorem representative {D : Set (Sample h)} {A : Flag (termRank (X).series.target)}
    (a : A ∈ generatedBy D) : ∃ i : Sample h, readout i = A := by
  letI := GridMetric.metric (G)
  have closed := (completeSpace_coe_iff_isComplete.mp (complete_image h)).isClosed
  exact closure_minimal (Set.image_subset_range readout D) closed a

theorem complete_generated (D : Set (Sample h)) :
    letI := GridMetric.metric (G)
    CompleteSpace (generatedBy D) := by
  letI := GridMetric.metric (G)
  apply completeSpace_coe_iff_isComplete.mpr
  intro f cf fs
  have full := completeSpace_coe_iff_isComplete.mp (complete_image h)
  obtain ⟨x,_,hx⟩ := full f cf (fs.trans (principal_mono.mpr fun _ a => representative (D := D) a))
  exact ⟨x,isClosed_iff_clusterPt.mp isClosed_closure x (cf.left.mono (le_inf hx fs)),hx⟩

theorem pair_generated {D J : Set (Sample h)}
    {A B : Flag (termRank (X).series.target)} (a : A ∈ generatedBy D) (b : B ∈ generatedBy J) :
    IsGaussian (law (G) A B) := by
  obtain ⟨i,rfl⟩ := representative a
  obtain ⟨j,rfl⟩ := representative b
  exact arbitrary_pair i j

#print axioms complete_image
#print axioms representative
#print axioms complete_generated
#print axioms pair_generated
end
end Graviterra.Passage
