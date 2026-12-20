import TetraStereo.Combinatorics.PassageProducts

/-! # A continuum of separated readings from countably many bit positions

Two distinct streams are eventually assigned different bit positions.
Every individual stream changes position at every stage. The ordinary
metric on each trajectory never becomes Cauchy. All fixed pair distances
nevertheless stabilize and are realized at once.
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

namespace Streams
open SignedOrbit

abbrev Prefix := Σ k : ℕ, Fin k → Bool
def number : Prefix ↪ ℕ :=
  ⟨(exists_injective_nat Prefix).choose,(exists_injective_nat Prefix).choose_spec⟩

def slot (w : World) (k : ℕ) := number ⟨k,fun i => w i.val⟩

theorem fresh (w : World) : Function.Injective (slot w) :=
  fun _ _ e => congrArg Sigma.fst (number.injective e)

theorem separate {w v : World} (e : w ≠ v) : ∀ᶠ k in atTop, slot w k ≠ slot v k := by
  obtain ⟨i,u⟩ := Function.ne_iff.mp e
  filter_upwards [eventually_gt_atTop i] with k l
  intro eq
  have z : (fun j : Fin k => w j.val) = (fun j : Fin k => v j.val) :=
    eq_of_heq (Sigma.mk.inj (number.injective eq)).2
  exact u (congrFun z ⟨i,l⟩)

def bit (h : SignedSelection.Output S) (i : ℕ) := primitiveFlag h (mark i true 0)

theorem unit (h : SignedSelection.Output S) (i : ℕ) :
    sq (E) (bit h i) (origin (E)) = 1 :=
  (AlphabetPlacement.gaussianEnergy (E) _ (normal_primitive h _)).trans NNReal.coe_one

theorem apart (h : SignedSelection.Output S) {i j : ℕ} (e : i ≠ j) :
    sq (E) (bit h i) (bit h j) = 2 := by
  have loc (t : ℕ) : Based {t} (bit h t) :=
    basedPrimitive h (mark_supported (Finset.mem_singleton_self _) _ _)
  have d : Disjoint ({i} : Finset ℕ) {j} := by simpa using e
  have m := center_cross h d (loc i) (loc j) (center_primitive h _) (center_primitive h _)
  rw [sq_expansion,unit,unit,m]
  norm_num

def sample (h : SignedSelection.Output S) (w : World) : Sample h where
  atStage k := bit h (slot w k)
  member _ := (Generated.basic _).mem_hull
  bounded := ⟨1,Eventually.of_forall fun _ => by rw [radius,unit,Real.sqrt_one]⟩

theorem never_close (h : SignedSelection.Output S) (w : World) {i j : ℕ} (e : i ≠ j) :
    sq (E) ((sample h w).atStage i) ((sample h w).atStage j) = 2 :=
  apart h ((fresh w).ne e)

theorem pair_distance {w v : World} (e : w ≠ v) :
    sq (G) (readout (sample h w)) (readout (sample h v)) = 2 := by
  apply (X).ordinaryDistance (.read (sample h w)) (.read (sample h v))
  exact tendsto_const_nhds.congr' ((separate e).mono fun k d => (apart h d).symm)

theorem injective (h : SignedSelection.Output S) :
    Function.Injective (fun w => (universeOf h).series.reading (sample h w)) := by
  intro x y e
  by_contra u
  have t := pair_distance (h := h) u
  dsimp only at e
  rw [e,sq_same] at t
  norm_num at t

#print axioms fresh
#print axioms separate
#print axioms unit
#print axioms apart
#print axioms never_close
#print axioms pair_distance
#print axioms injective
end Streams
end
end Graviterra.Passage
