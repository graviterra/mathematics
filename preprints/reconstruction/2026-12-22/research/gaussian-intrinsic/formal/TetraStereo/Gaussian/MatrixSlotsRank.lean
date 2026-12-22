import TetraStereo.Gaussian.MatrixSlotsProjection
import TetraStereo.Gaussian.HatOperatorRank
import TetraStereo.Gaussian.HatOperations

/-!
# Graviterra — images of prefix projections in the arithmetic quotient

A varying sequence of selections has rank equal to the ultralimit
of the selected fractions. Every partial reindexing has an arithmetic
graph, including those whose support is negligible.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear Hat Filter
open scoped Topology

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

theorem operation_graph (f : Family) :
    Named {z : Bool → Space (gaussian I u hu) | operation I u hu f (z false) = z true} :=
  named_graph _ (ops I u hu f)

theorem operation_rank (A : ∀ n, Finset (Bits (depth n))) :
    Tendsto (fun n => ((A n).card : ℝ) / 2^(depth n)) (along (gaussian I u hu))
      (𝓝 (weight (Set.range (operation I u hu
        (fun n p => if p ∈ A n then some p else none))))) := by
  apply (image_limit (gaussian I u hu) (ops I u hu (fun n => select (A n)))).congr
  intro n
  exact (repeat_size I (slotMap (available n) (select (A n)))).trans
    (project_size (available n) (A n))

#print axioms operation_graph
#print axioms operation_rank

end Graviterra.MatrixSlots
