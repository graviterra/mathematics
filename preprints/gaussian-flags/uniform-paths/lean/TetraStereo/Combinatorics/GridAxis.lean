import TetraStereo.Combinatorics.GridOppositeCut
import TetraStereo.Combinatorics.GridMetricGenerated
import TetraStereo.Combinatorics.AlphabetPlacementCuts

/-! The signed tests determine the complete metric of one bit.
The negative reading is the actual opposite of the positive reading. -/
namespace Graviterra.GridMetric
open MeasureTheory Set Replication RankForcing RankForcing.Table SignedOrbit SignedSelection
  ProbabilityTheory
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S

private lemma oppositeLaw (A B : Flag (termRank S))
    (m : Normal A 1)
    (j : ∀ p q, (termRank S).r (A.cut p ⊓ B.cut q) =
      std.real {z | p ≤ z ∧ q ≤ -z}) : plus (G) A B = origin (G) := by
  haveI : IsProbabilityMeasure std := by unfold std; infer_instance
  have e (p : ℝ) : (termRank S).r ((plus (G) A B).cut p) =
      std.real {z : ℝ | p ≤ z + -z} :=
    sumRank (μ := std) (x := id) (y := fun z : ℝ => -z)
      (G).strict (G).down A.anti B.anti measurable_id measurable_id.neg m j p
  apply (sq_sep (G) _ _).mp
  rw [energy (G) (plus (G) A B) (μ := std) (x := fun z : ℝ => z + -z) (by fun_prop) e]
  simp

set_option maxHeartbeats 400000 in
theorem wire_opposite (g : Perm) (i : ℕ) :
    plus (G) (wire h g i true) (wire h g i false) = origin (G) := by
  haveI : IsProbabilityMeasure std := by unfold std; infer_instance
  let f : ℝ → Plane := fun x => (x,-x)
  have mf : Measurable f := by unfold f; fun_prop
  let μ := std.map f
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map mf.aemeasurable
  have x : μ.map Prod.fst = std := by
    rw [show μ = std.map f from rfl, Measure.map_map measurable_fst mf]
    exact Measure.map_id
  have y : μ.map Prod.snd = std := by
    rw [show μ = std.map f from rfl, Measure.map_map measurable_snd mf]
    simpa [std] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hit (p q : ℝ) : μ.real {z | p ≤ z.1 ∧ q ≤ z.2} =
      std.real {z | p ≤ z ∧ q ≤ -z} :=
    map_measureReal_apply mf (s := {z : Plane | p ≤ z.1 ∧ q ≤ z.2})
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd))
  have r (p q : ℚ) : S.r (.meet (cut g i true p) (cut g i false q)) =
      μ.real {z | p ≤ z.1 ∧ q ≤ z.2} := by
    rw [h.opposite,hit]
    congr 1
    ext t
    simp only [mem_Icc,mem_setOf_eq]
    exact and_congr_right fun _ => by constructor <;> intro <;> linarith
  let m := withJoint (marginalPair h (rename g (mark i true 0)) (rename g (mark i false 0))) x y r
  have j : ∀ p q, (termRank S).r ((wire h g i true).cut p ⊓ (wire h g i false).cut q) =
      std.real {z | p ≤ z ∧ q ≤ -z} := by
    intro p q
    have e := (actual m).joint p q
    exact e.trans (hit p q)
  exact oppositeLaw _ _ (normal_primitive h _) j

lemma wire_energy (g : Perm) (i : ℕ) (s : Bool) :
    sq (G) (wire h g i s) (origin (G)) = 1 := by
  simpa using AlphabetPlacement.gaussianEnergy (G) (wire h g i s) (normal_primitive h _)

theorem wire_cross (g : Perm) (i : ℕ) (s t : Bool) :
    cross (G) (wire h g i s) (wire h g i t) = if s = t then 1 else -1 := by
  have e := opposite_cross (G) (wire_opposite h g i)
  rw [wire_energy] at e
  cases s <;> cases t
  · rw [cross_self,wire_energy,if_pos rfl]
  · rw [cross_symm]; exact e
  · exact e
  · rw [cross_self,wire_energy,if_pos rfl]

#print axioms wire_opposite
#print axioms wire_energy
#print axioms wire_cross
end
end Graviterra.GridMetric
