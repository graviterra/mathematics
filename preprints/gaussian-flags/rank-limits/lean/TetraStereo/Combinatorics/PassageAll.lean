import TetraStereo.Combinatorics.PassageBounded

/-! # One model for the whole bounded sequence space

Raw samples at each stage evaluate the same expression on the same
indices. Its boundedness follows from the limiting distance to zero.
Representatives of the same point can differ at every stage.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication
open scoped NNReal
noncomputable section

variable {S : SignedSelection.Rules} (h : SignedSelection.Output S)
local notation "E" => realized S

structure Sample where
  atStage : ℕ → Flag (termRank S)
  member : ∀ k, atStage k ∈ generatedHull h
  bounded : ∃ C : ℝ, ∀ᶠ k in along, radius (atStage k) ≤ C

def universeOf : Family h (Sample h) where
  value k a := a.atStage k
  mem k a := a.member k
  bound a := a.bounded

variable {h}
local notation "X" => universeOf h
local notation "G" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

theorem membership (a : Formula (Sample h)) (k : ℕ) :
    a.run (E) ((X).value k) ∈ generatedHull h := by
  induction a with
  | zero => exact Generated.zero.mem_hull
  | read i => exact i.member k
  | scaleBy c _ u => exact hullScale u c.coe_nonneg
  | add _ _ u v => exact hullAdd u v

def evaluate (a : Formula (Sample h)) : Sample h where
  atStage k := a.run (E) ((X).value k)
  member := membership a
  bounded := by
    have d := ((X).distance a .zero).sqrt
    exact ⟨_,(d.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ e => le_of_lt e⟩

theorem read_evaluate (a : Formula (Sample h)) :
    readout (evaluate a) = a.run (G) readout := by
  apply ((X).identity (.read (evaluate a)) a).mpr
  change Tendsto (fun k => sq (E) (a.run (E) ((X).value k)) (a.run (E) ((X).value k))) along _
  simp only [sq_same]
  exact tendsto_const_nhds

theorem same_point (a b : Sample h) :
    readout a = readout b ↔ Tendsto (fun k => sq (E) (a.atStage k) (b.atStage k)) along (𝓝 0) :=
  (X).identity (.read a) (.read b)

theorem arbitrary_pair (a b : Sample h) :
    IsGaussian (law (G) (readout a) (readout b)) :=
  (X).gaussian (.read a) (.read b)

theorem in_range (a : Formula (Sample h)) : a.run (G) readout ∈ Set.range readout :=
  ⟨evaluate a,read_evaluate a⟩

#print axioms universeOf
#print axioms evaluate
#print axioms read_evaluate
#print axioms same_point
#print axioms arbitrary_pair
#print axioms in_range
end
end Graviterra.Passage
