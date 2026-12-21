import TetraStereo.Combinatorics.ScopeFlags

/-! # The two-point laws transport individual equations of flags

Even if no single chart contains every name, two scaled distance
tests force a proposed sum. No associativity hypothesis is needed.
-/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric
noncomputable section
variable {ι κ : Type} [DecidableEq ι] {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "Y" => Family.series (universeOf h)
open Replication ProbabilityTheory
namespace Charts
variable (D : Charts h ι κ)
local notation "G" => realized D.globalTable
local notation "Z" => realized (Series.target (Family.series (universeOf h)))
local notation "R" => Series.reading (Family.series (universeOf h))
open AlphabetPlacement MeasureTheory
variable {s : Finset ι} {x y z : κ}

theorem marginal (dx : D.dom x ⊆ s) (a : ℝ) :
    (termRank D.globalTable).r ((D.flag x).cut a) =
      (gaussianReal 0 ((Y).var (D.eval s x))).real (Set.Ici a) :=
  (termSize _ _).trans ((D.mass dx a).trans ((Y).mass _ _))

theorem centered (x : κ) : average (D.flag x) = 0 := by
  rw [average_real (D.flag x) (μ := gaussianReal 0 ((Y).var (D.eval (D.dom x) x)))
    measurable_id' (memLp_id_gaussianReal' 2 (by simp))
    (D.marginal (Finset.Subset.refl _)),integral_id_gaussianReal]

theorem radius_eq (dx : D.dom x ⊆ s) :
    sq (G) (D.flag x) (origin (G)) = sq (Z) ((R) (D.eval s x)) (origin (Z)) :=
  (gaussianEnergy _ _ (D.marginal dx)).trans ((Y).energy _).symm

theorem distance (dx : D.dom x ⊆ s) (dy : D.dom y ⊆ s) :
    sq (G) (D.flag x) (D.flag y) = sq (Z) ((R) (D.eval s x)) ((R) (D.eval s y)) := by
  rw [GridMetric.sq,GridMetric.sq,D.pair_law dx dy]

theorem radial_eq (dx : D.dom x ⊆ s) (dy : D.dom y ⊆ s) {r : ℝ} (hr : 0 ≤ r) :
    sq (G) (D.flag y) (scale (G) r (D.flag x)) =
      sq (Z) ((R) (D.eval s y)) (scale (Z) r ((R) (D.eval s x))) := by
  rw [sq_symm,sq_symm (Z),radial _ _ _ _ hr,radial (Z) _ _ _ hr,D.distance dx dy,
    D.radius_eq dx,D.radius_eq dy]

theorem identify (dx : D.dom x ⊆ s) (dy : D.dom y ⊆ s) :
    D.flag x = D.flag y ↔ (R) (D.eval s x) = (R) (D.eval s y) := by
  rw [← sq_sep (G),← sq_sep (Z),D.distance dx dy]

theorem rescale (dx : D.dom x ⊆ s) (dy : D.dom y ⊆ s) {r : ℝ} (hr : 0 ≤ r) :
    D.flag y = scale (G) r (D.flag x) ↔
      (R) (D.eval s y) = scale (Z) r ((R) (D.eval s x)) := by
  rw [← sq_sep (G),← sq_sep (Z),D.radial_eq dx dy hr]

theorem sum (dx : D.dom x ⊆ s) (dy : D.dom y ⊆ s) (dz : D.dom z ⊆ s) :
    D.flag z = plus (G) (D.flag x) (D.flag y) ↔
      (R) (D.eval s z) = plus (Z) ((R) (D.eval s x)) ((R) (D.eval s y)) := by
  constructor
  · intro e
    apply sum_forced
    · rw [← D.radial_eq dx dz (by norm_num : (0:ℝ) ≤ 2),← D.distance dx dy,e,plus_left]
    · rw [← D.radial_eq dy dz (by norm_num : (0:ℝ) ≤ 2),← D.distance dx dy,e,plus_right]
  intro e
  apply sum_forced
  · rw [D.radial_eq dx dz (by norm_num : (0:ℝ) ≤ 2),D.distance dx dy,e,plus_left]
  · rw [D.radial_eq dy dz (by norm_num : (0:ℝ) ≤ 2),D.distance dx dy,e,plus_right]

#print axioms marginal
#print axioms centered
#print axioms radius_eq
#print axioms distance
#print axioms radial_eq
#print axioms identify
#print axioms rescale
#print axioms sum
end Charts
end
end Graviterra.Scope
