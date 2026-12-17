import TetraStereo.Combinatorics.UniversalMolJointFastRank
import TetraStereo.Combinatorics.UniversalMolJointCountMeter
import TetraStereo.Combinatorics.UniversalPotentialMeterBound

/-!
# Work to list all accepted ranks of a scalar cut polynomial

The scan shares one coefficient list across the rank tests. Charge
the degree traversal, generation of the candidate range and the
linear or general test at every candidate, including ranks with no corresponding
real root. When the scalar support is finite, the accepted ranks
are in bijection with its distinct values.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell Universal.Work HexagonCage.Runtime

variable (f : Formula Unit)

def scalarRanksM : Meter (List ℕ) :=
  (cutCoeffsM f).next fun q =>
    ((cutBoundM f).next (Potential.rangeM 0)).next fun js => select js (fastRankM f q)

def scalarRanksCost :=
  let n := Energy.cutBound () f
  let tests := cells (List.range n) (fastRankCost f (cutCoeffs f))
  cutCoeffsCost f + (formulaNodes f + (n+1) + 1 + tests + 1) + 1

@[simp] theorem scalarRanksM_out : (scalarRanksM f).out = scalarRanks f := by
  simp only [scalarRanksM,Meter.next,select,cutCoeffsM_out,cutBoundM_out,
    Potential.rangeM_out,fastRankM_out,scalarRanks,List.range_eq_range']

theorem scalarRanksM_steps : (scalarRanksM f).steps = scalarRanksCost f := by
  simp only [scalarRanksM,Meter.next,select,cutCoeffsM_out,cutCoeffsM_steps,
    cutBoundM_out,cutBoundM_steps,Potential.rangeM_out,Potential.rangeM_steps,
    fastRankM_steps,scalarRanksCost,List.range_eq_range']

theorem scalarRanksM_spec (fin : (ray f).Finite) :
    Set.BijOn (rootRank (cutCoeffs f)) (ray f) ((scalarRanksM f).out.toFinset : Set ℕ) ∧
      (scalarRanksM f).steps = scalarRanksCost f := by
  rw [scalarRanksM_out]
  exact ⟨scalarRanks_bijection f fin,scalarRanksM_steps f⟩

assert_kernel_only scalarRanksM_out
assert_kernel_only scalarRanksM_steps
assert_kernel_only scalarRanksM_spec

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
