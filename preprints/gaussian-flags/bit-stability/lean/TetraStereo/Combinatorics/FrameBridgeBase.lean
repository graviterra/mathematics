import TetraStereo.Combinatorics.FrameBridgeAxes
import TetraStereo.Combinatorics.SeedSelection

/-! # From finite-support path data to every finite harmonic test

The table is still an external hypothesis. All coded constraints and
all finite harmonic tests, including simultaneous exact independence
on the chosen blocks, are consequences of this single input.
-/
namespace Graviterra.Seed.PathTable
open RankForcing SignedOrbit SignedSelection MeasureTheory
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
    {T : Table U W} (M : PathTable T)

def toBase : Base T where
  zero := M.zero
  F := M.flags
  anti ha := M.anti ha.world_local
  full := by rw [flags,world_zero,M.neutral,if_pos le_rfl]
  hom ha hc p := by rw [M.scales ha hc.le,cutScale,if_pos hc]
  sum d ha hb p q := by
    unfold flags
    rw [world_add d ha hb,M.combine_eq d ha.world_local hb.world_local]
    exact M.meet_le d ha.world_local hb.world_local p q
  combine := M.combine
  plus_eq d ha hb := by
    unfold flags
    rw [world_add d ha hb,M.combine_eq d ha.world_local hb.world_local]
  move := M.move
  act := M.act_flags
  gate b := by unfold flags;rw [world_gate]
  prod d a b := M.prod d (M.block a) (M.block b)
  law := M.joint
  cuts _ _ := M.measures _ _
  origin := M.at_origin
  add d ha hb hc hd := by
    unfold joint
    rw [world_add d ha hc,world_add d hb hd]
    exact M.add d ha.world_local hb.world_local hc.world_local hd.world_local
  diagonal h _ _ hc hd := M.joint_self h hc hd
  P := M.pairLaw
  prob := M.pair_prob
  first b := by rw [M.pair_spec]; exact M.mean _
  unit b := by rw [M.pair_spec]; exact M.energy _
  other := M.other
  dist b := by rw [M.pair_spec]; exact M.distance _
  single := M.single
  dual := M.dual

include M

theorem finite : SignedSelection.feasible := M.toBase.finite

theorem selected : ∃ S : Rules, ∃ h : Output S, Pairs S ∧
    ∀ s, GridMetric.total h s 1 = GridMetric.total h s SignedOrbit.gate :=
  M.toBase.selected

#print axioms toBase
#print axioms finite
#print axioms selected
end
end Graviterra.Seed.PathTable
