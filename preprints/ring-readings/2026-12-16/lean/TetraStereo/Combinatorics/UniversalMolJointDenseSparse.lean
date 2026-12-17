import TetraStereo.Combinatorics.UniversalMolJointDenseCount
import TetraStereo.Combinatorics.UniversalAtlasAvailable

/-!
# Proper pose counts from partial arrays of forced squared distances

The input observation array contains consequences of the original rows.
The adaptive scan asks for at most four complete rows. When all answers
are available, every realization has the reconstructed table, even if
some entries were never observed. Feasibility and the orientation count
are checked against the original rows. A missing answer merely requests
another method.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open HexagonStrip HexagonCage HexagonCage.Runtime Universal.Flip.Fan

variable {n : ℕ} (o : Fin n) (O : Atlas.Observations (Fin n)) (cs : List (Constraint (Fin n)))

/-- This partial procedure uses `none` for an unavailable pivot row. -/
def sparseCountM : Meter (Option ℕ) :=
  (Atlas.availableM o O).next fun ready =>
    if ready then
      (Atlas.tableM o (Atlas.zeroFill O)).next fun table =>
        (denseCountM o (Atlas.atPair table) cs).localOp some
    else unitOp none

def sparseCountCost (n m : ℕ) := 15*n + 17 + Atlas.tableCost n + denseCountCost n m + 3

theorem sparseCountM_steps : (sparseCountM o O cs).steps ≤ sparseCountCost n cs.length := by
  have scan := Atlas.availableM_steps o O
  have tab := Atlas.tableM_steps o (Atlas.zeroFill O)
  have dense := denseCountM_steps o (Atlas.atPair (Atlas.tableM o (Atlas.zeroFill O)).out) cs
  simp only [sparseCountM,sparseCountCost,Meter.next,Meter.localOp,unitOp]
  split <;> dsimp only <;> omega

theorem sparseCountM_some :
    (sparseCountM o O cs).out.isSome = true ↔ (Atlas.availableM o O).out = true := by
  cases ready : (Atlas.availableM o O).out <;>
    simp [sparseCountM,Meter.next,Meter.localOp,unitOp,ready]

theorem sparseCountM_spec
    (h : ∀ p, Realizes cs p → ∀ i j r, O i j = some r → ‖p i-p j‖^2 = (r:ℝ))
    (k : ℕ) (ok : (sparseCountM o O cs).out = some k) : count cs = some k := by
  have ready := (sparseCountM_some o O cs).mp (Option.isSome_iff_exists.mpr ⟨k,ok⟩)
  simp only [sparseCountM,Meter.next,ready,if_true,Meter.localOp,Option.some.injEq] at ok
  rw [← ok]
  apply denseCountM_spec
  intro p hp i j
  have forced := Atlas.available_forces (D := fun x y => ‖p x-p y‖^2) ready
    ⟨p,fun _ _ => rfl,hp.1⟩ (h p hp)
  rw [Atlas.tableM_out]
  exact (congrFun (congrFun forced i) j).symm

assert_kernel_only sparseCountM_steps
assert_kernel_only sparseCountM_some
assert_kernel_only sparseCountM_spec
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
