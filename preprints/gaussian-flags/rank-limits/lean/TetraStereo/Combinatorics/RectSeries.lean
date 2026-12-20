import TetraStereo.Combinatorics.RectMetric
import TetraStereo.Combinatorics.PassageReadings

/-! # Exact metric and cross moments of the simultaneous readings

The stage value of a column may have small positive variance at every
stage and still vanish at the limit. Replacing it by the origin changes
its distance by a quantity tending to zero. Thus the conclusion uses
the original values, even at vanishing variance.
-/
namespace Graviterra.Passage.Series
open Filter Topology RankForcing RankForcing.Table GridMetric Replication AlphabetPlacement
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type} (X : Series h ι)
local notation "G" => realized S
local notation "H" => realized X.target

lemma usedEnergy (i : ι) :
    Tendsto (fun k => sq (G) (X.used k i) (origin (G))) along
      (𝓝 (sq (H) (X.reading i) (origin (H)))) := by
  simp only [X.energy, fun k => gaussianEnergy (G) _ (X.law1 k i)]
  exact (X.varianceLimit i).mono_left refines

lemma sqUsedLimit (i j : ι) :
    Tendsto (fun k => sq (G) (X.used k i) (X.used k j)) along
      (𝓝 (sq (H) (X.reading i) (X.reading j))) :=
  sq_from_rational (G) (H) (X.intersection i j) ((X.usedEnergy i).add (X.usedEnergy j))

lemma originReplacement (i : ι) :
    Tendsto (fun k => sq (G) (X.used k i) (X.value k i)) atTop (𝓝 0) := by
  by_cases e : X.var i = 0
  · have lim := X.conv i
    rw [e, NNReal.coe_zero] at lim
    simpa only [used, if_pos e, fun k => sq_symm (G) (origin (G)) (X.value k i)] using lim
  simp only [used, if_neg e, sq_same]
  exact tendsto_const_nhds

theorem sqValueLimit (i j : ι) :
    Tendsto (fun k => sq (G) (X.value k i) (X.value k j)) along
      (𝓝 (sq (H) (X.reading i) (X.reading j))) :=
  sq_perturb (G) (cost_nonneg _ _ _) (X.sqUsedLimit i j)
    ((X.originReplacement i).mono_left refines) ((X.originReplacement j).mono_left refines)

lemma valueEnergy (i : ι) :
    Tendsto (fun k => sq (G) (X.value k i) (origin (G))) along
      (𝓝 (sq (H) (X.reading i) (origin (H)))) := by
  rw [X.energy]
  exact (X.conv i).mono_left refines

theorem crossValueLimit (i j : ι) :
    Tendsto (fun k => cross (G) (X.value k i) (X.value k j)) along
      (𝓝 (cross (H) (X.reading i) (X.reading j))) :=
  cross_from_sq (G) (H) ((X.valueEnergy i).add (X.valueEnergy j)) (X.sqValueLimit i j)

theorem readout_eq (i j : ι) :
    X.reading i = X.reading j ↔
      Tendsto (fun k => sq (G) (X.value k i) (X.value k j)) along (𝓝 0) := by
  rw [← sq_sep (H)]
  exact ⟨fun hz => hz ▸ X.sqValueLimit i j, fun c => tendsto_nhds_unique (X.sqValueLimit i j) c⟩

#print axioms usedEnergy
#print axioms sqUsedLimit
#print axioms originReplacement
#print axioms sqValueLimit
#print axioms valueEnergy
#print axioms crossValueLimit
#print axioms readout_eq
end
end Graviterra.Passage.Series
