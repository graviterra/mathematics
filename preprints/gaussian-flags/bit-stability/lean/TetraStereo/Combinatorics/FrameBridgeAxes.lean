import TetraStereo.Combinatorics.FrameBridgeTable

/-! # Every signed point has its one-axis law

Present each point through a single bit permutation. Comparison of joint cuts
identifies the law even when the names, thresholds and supports differ.
-/
namespace Graviterra.Seed.PathTable
open RankForcing SignedOrbit SignedSelection MeasureTheory Set
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
    {T : Table U W} (M : PathTable T)

def pairLaw (b : Bool) := M.joint (point (mark 0 b 0)) (point (mark 0 (!b) 0))

instance pair_prob (b : Bool) : IsProbabilityMeasure (M.pairLaw b) := M.joint_prob _ _

theorem pair_spec (b : Bool) : M.pairLaw b = M.law (oneAxis b) (oneAxis (!b)) := by
  have e (s : Bool) : world (point (mark 0 s 0)) = oneAxis s := by
    rw [(On.basic (mark_supported (Finset.mem_singleton_self 0) s 0)).world_eq, framePath_mark]
    rfl
  rw [pairLaw,joint,e,e]

theorem orbit (g : Perm) (j : ℕ) (b : Bool) :
    M.joint (point (rename g (mark j b 0))) (point (rename g (mark j (!b) 0))) = M.pairLaw b := by
  obtain ⟨u,hu⟩ := axisMove j
  rw [← movePoint,← movePoint,M.joint_move,← hu,← hu,M.joint_move]
  rfl

theorem single (l : Label) :
    (M.joint (point l) (point l)).map Prod.fst = (M.pairLaw l.sign).map Prod.fst := by
  obtain ⟨i,g,hg⟩ := present l
  have e : point l = point (rename g (mark i l.sign 0)) := by
    calc
      _ = point (rename g (mark i l.sign l.threshold)) := congrArg point hg
      _ = _ := rfl
  rw [e,← M.orbit g i l.sign]
  exact (M.measures _ _).marginal (M.measures _ _)

theorem dual (g : Perm) (j : ℕ) (b : Bool) (c : ℝ) (hc : 0 ≤ c) :
    M.joint (c • point (rename g (mark j b 0))) (c • point (rename g (mark j (!b) 0))) =
      (M.pairLaw b).map (fun z => (c*z.1,c*z.2)) := by
  obtain ⟨_,ha⟩ := onPoint (rename g (mark j b 0))
  obtain ⟨_,hb⟩ := onPoint (rename g (mark j (!b) 0))
  rw [M.joint_scale ha hb hc hc,M.orbit]

theorem reverse_margin (b : Bool) :
    (M.pairLaw b).map Prod.snd = (M.pairLaw (!b)).map Prod.fst := by
  haveI := Measure.isProbabilityMeasure_map (μ := M.pairLaw b) measurable_snd.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := M.pairLaw (!b)) measurable_fst.aemeasurable
  apply Measure.ext_of_Ici
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((M.pairLaw b).map Prod.snd).real (Ici x) = ((M.pairLaw (!b)).map Prod.fst).real (Ici x)
  rw [map_measureReal_apply measurable_snd measurableSet_Ici,
    map_measureReal_apply measurable_fst measurableSet_Ici]
  exact ((M.measures _ _).right x).symm.trans ((M.measures _ _).left x)

theorem other (b : Bool) : (∫ z, z.2^2 ∂M.pairLaw b) = 1 := by
  calc
    _ = ∫ x : ℝ, x^2 ∂(M.pairLaw b).map Prod.snd :=
      (integral_map measurable_snd.aemeasurable (by fun_prop)).symm
    _ = _ := by
      rw [M.reverse_margin,integral_map measurable_fst.aemeasurable (by fun_prop),M.pair_spec]
      exact M.energy _

#print axioms pair_spec
#print axioms orbit
#print axioms single
#print axioms dual
#print axioms reverse_margin
#print axioms other
end
end Graviterra.Seed.PathTable
