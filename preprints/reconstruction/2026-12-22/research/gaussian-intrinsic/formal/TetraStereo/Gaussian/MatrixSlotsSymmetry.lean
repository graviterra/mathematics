import TetraStereo.Gaussian.MatrixSlotsOperation
import TetraStereo.Gaussian.MatrixSlotsCommute

/-!
# Graviterra — the row selections commute with both hidden generators

The commutation is exact at every stage, and hence on the whole
function quotient. Symmetry in the frame index is maintained by
using one and the same stage map on each component.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Hat Shear

lemma commute_lift {S : Hat.System} (A B : Operators S)
    (e : ∀ n, A n * B n = B n * A n) :
    liftEnd S A * liftEnd S B = liftEnd S B * liftEnd S A := by
  rw [← map_mul,← map_mul,show A * B = B * A from funext e]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) (f : Family)

theorem operation_shear :
    operation I u hu f * shear I u hu = shear I u hu * operation I u hu f := by
  apply commute_lift
  intro n
  exact congrArg (repeatFrame I) (commutes_U (available n) (f n))

theorem operation_cuber :
    operation I u hu f * cuber I u hu = cuber I u hu * operation I u hu f := by
  apply commute_lift
  intro n
  exact congrArg (repeatFrame I) (commutes_L (available n) (f n))

#print axioms commute_lift
#print axioms operation_shear
#print axioms operation_cuber

end Graviterra.MatrixSlots
