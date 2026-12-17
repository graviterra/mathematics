import TetraStereo.Combinatorics.UniversalMolAdmitCompact
import TetraStereo.Combinatorics.UniversalMolAdmitPlan
import TetraStereo.Combinatorics.UniversalMolWorkExpand

/-!
# Ideal ring inputs with labelled hydrogens

All single bonds have length one. Distances and angles below are model
data. An ordering of two hydrogens at the same carbon is an observation
about labels and gives no CIP stereocenter.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Replay
open Lens.Intake.Admit

def unitBonds : Plan := { byOrder := #[{},.exactly 1] }

def unitRows {n : ℕ} (cs : List (Constraint (Fin n))) : Plan :=
  {unitBonds with extra := some ⟨n,cs⟩}

/-- Unit six-cycle with tetrahedral bend cosines. The one extra scalar
is the squared distance across the ring between 0 and 3. -/
def sulfur (q : ℚ) : Plan :=
  unitRows (n := 6)
    [.bend 5 0 1 (.exactly (-1/3)),.bend 0 1 2 (.exactly (-1/3)),
     .bend 1 2 3 (.exactly (-1/3)),.bend 2 3 4 (.exactly (-1/3)),
     .bend 3 4 5 (.exactly (-1/3)),.bend 4 5 0 (.exactly (-1/3)),
     .dot 0 3 0 (.exactly q)]

/-- Each H makes a cosine of −1/2 with both carbon neighbors of its
parent. There are no supplied H–H distances. -/
def triangle (extra : List (Constraint (Fin 9))) : Plan :=
  unitRows
    ([.bend 1 0 3 (.exactly (-1/2)),.bend 2 0 3 (.exactly (-1/2)),
      .bend 1 0 4 (.exactly (-1/2)),.bend 2 0 4 (.exactly (-1/2)),
      .bend 0 1 5 (.exactly (-1/2)),.bend 2 1 5 (.exactly (-1/2)),
      .bend 0 1 6 (.exactly (-1/2)),.bend 2 1 6 (.exactly (-1/2)),
      .bend 0 2 7 (.exactly (-1/2)),.bend 1 2 7 (.exactly (-1/2)),
      .bend 0 2 8 (.exactly (-1/2)),.bend 1 2 8 (.exactly (-1/2))] ++ extra)

/-- Written sites, expanded sites, expanded bonds and the ordered
neighbors of each materialized hydrogen. -/
def graph (s : String) : Option (ℕ × ℕ × ℕ × List (List ℕ)) := do
  let m ← (compactM s).out.toOption
  let g := (MolMirror.Port.Flux.Hydrogen.rawM m).out
  return (m.atomCount,g.atomCount,g.bonds.length,g.neighborOrder.drop m.atomCount)

#guard graph "P12P3P1P23" == some (4,4,6,[])
#guard graph "S1SSSSS1" == some (6,6,6,[])
#guard graph "C1CC1" == some (3,9,9,[[0],[0],[1],[1],[2],[2]])

set_option maxHeartbeats 1000000 in
theorem cage_size : graph "P12P3P1P23" = some (4,4,6,[]) := by
  decide +kernel

assert_kernel_only cage_size

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Replay
