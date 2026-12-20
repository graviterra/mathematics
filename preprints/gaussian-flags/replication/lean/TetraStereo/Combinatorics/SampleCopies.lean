import TetraStereo.Combinatorics.PassageAll
import TetraStereo.Combinatorics.PassageMotion

/-! # Simultaneous replication survives radial correction

A stage may have zero radius even when the limiting radius is positive.
The common filter discards those exceptional stages. At limiting radius
zero both tests use the origin.
-/
namespace Graviterra.Passage.Sample
open Filter Topology GridMetric RankForcing RankForcing.Table SignedSelection
noncomputable section
variable {S : SignedSelection.Rules} {h : Output S}
local notation "X" => universeOf h
local notation "Y" => Family.series (universeOf h)
local notation "E" => realized S

theorem used_scale (a : Sample h) :
    ∀ᶠ k in along, (Y).used k a = scale (E) ((X).length a)
      (scale (E) (radius (a.atStage k))⁻¹ (a.atStage k)) := by
  by_cases z : (X).length a = 0
  · have za : (Y).var a = 0 := Subtype.ext (by
      change (X).length a ^ 2 = (0:ℝ)
      rw [z]; norm_num)
    refine Eventually.of_forall fun k => ?_
    rw [Series.used,if_pos za,z,scale_nonpos _ le_rfl]
  have pos : 0 < (X).length a := lt_of_le_of_ne ((X).nonneg a) (Ne.symm z)
  have nz : (Y).var a ≠ 0 := by
    intro e
    have t : (X).length a ^ 2 = (0:ℝ) := congrArg NNReal.toReal e
    exact (pow_pos pos 2).ne' t
  filter_upwards [((X).tends a).eventually (lt_mem_nhds pos)] with k u
  rw [Series.active _ _ nz]
  change (X).fixed k a = _
  rw [Family.fixed,Family.axis,if_pos u]
  rfl

theorem copies_used {a b : Sample h} {P : ℕ → Placement}
    (p : ∀ᶠ k in along, Copies (P k) (a.atStage k) (b.atStage k)) :
    ∀ᶠ k in along, Copies (P k) ((Y).used k a) ((Y).used k b) := by
  have same : ∀ᶠ k in along, radius (a.atStage k) = radius (b.atStage k) :=
    p.mono fun _ e => congrArg Real.sqrt (Copies.distance h e Copies.zero)
  have eq : (X).length a = (X).length b :=
    tendsto_nhds_unique_of_eventuallyEq ((X).tends a) ((X).tends b) same
  filter_upwards [p,same,used_scale a,used_scale b] with k d r u v
  rw [u,v,eq,r]
  exact (d.scale _).scale _

#print axioms used_scale
#print axioms copies_used
end
end Graviterra.Passage.Sample
