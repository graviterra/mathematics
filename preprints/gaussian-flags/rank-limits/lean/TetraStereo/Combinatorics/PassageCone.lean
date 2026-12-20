import TetraStereo.Combinatorics.PassageFit
import TetraStereo.Combinatorics.RectGeneralPair

/-! # A simultaneous isometric cone of Gaussian readings

The proof is by closure of the comparison between a limiting flag
and its stage evaluations. Neither the intermediate squared norms
nor their Gaussian laws are extra inputs to a sum.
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

variable {X} {A B : Flag (termRank X.target)} {Y Z : ℕ → Flag (termRank S)}

local notation "clean" => adjust (X := X)

theorem Fit.adjusted (a : X.Fit A Y) : X.Fit A (clean A Y) := by
  classical
  unfold adjust
  split
  next e => subst A; exact X.fit_zero
  exact a

theorem Fit.small (a : X.Fit A Y) :
    Tendsto (fun k => sq (E) (clean A Y k) (Y k)) along (𝓝 0) := by
  classical
  unfold adjust
  split
  next e =>
    subst A
    have u := a.limit
    rw [sq_same] at u
    simpa only [fun k => sq_symm (E) (origin (E)) (Y k)] using u
  simp only [sq_same]
  exact tendsto_const_nhds

theorem Fit.distance (a : X.Fit A Y) (b : X.Fit B Z) :
    Tendsto (fun k => sq (E) (Y k) (Z k)) along (𝓝 (sq (G) A B)) := by
  refine sq_perturb (E) (cost_nonneg _ _ _) ?_ a.small b.small
  exact sq_from_rational (E) (G) (fun p q => (a.cut p).joint (b.cut q))
    (a.adjusted.limit.add b.adjusted.limit)

theorem Fit.gaussian (a : X.Fit A Y) (b : X.Fit B Z) : IsGaussian (law (G) A B) :=
  hull_pair_limit (l := along) (G) a.normal b.normal a.adjusted.member b.adjusted.member
    (fun _ _ p q => (a.cut p).joint (b.cut q))

theorem Fit.crossLimit (a : X.Fit A Y) (b : X.Fit B Z) :
    Tendsto (fun k => cross (E) (Y k) (Z k)) along (𝓝 (cross (G) A B)) :=
  cross_from_sq (E) (G) (a.limit.add b.limit) (a.distance b)

theorem Fit.add (a : X.Fit A Y) (b : X.Fit B Z) :
    X.Fit (plus (G) A B) (fun k => plus (E) (Y k) (Z k)) := by
  refine ⟨a.track.add b.track,fun k => hullAdd (a.member k) (b.member k),
    a.normal.plus b.normal (a.gaussian b),?_⟩
  simp only [plus_energy]
  exact (a.limit.add b.limit).add ((a.crossLimit b).const_mul 2)

theorem Fit.scaleBy (a : X.Fit A Y) (c : ℝ) (p : 0 ≤ c) :
    X.Fit (scale (G) c A) (fun k => scale (E) c (Y k)) := by
  refine ⟨a.track.scaleBy c p,fun k => hullScale (a.member k) p,a.normal.scale p,?_⟩
  simp only [radial _ _ _ c p,sq_same,mul_zero,add_zero]
  exact (a.limit.const_mul c).add (a.limit.const_mul (c^2-c))

#print axioms Fit.distance
#print axioms Fit.gaussian
#print axioms Fit.crossLimit
#print axioms Fit.add
#print axioms Fit.scaleBy
end Series
end
end Graviterra.Passage
