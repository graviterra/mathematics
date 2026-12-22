import TetraStereo.Gaussian.MatrixCutsLength
import TetraStereo.Gaussian.HatOperatorRank

/-!
# Graviterra — the exact kernel of the product of prefix matrix rings

The product action factors through exactly the sequences of vanishing
normalized image length. Thus the rank quotient embeds as a unital
subring of the arithmetic operators.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear Hat Filter
open scoped Topology

abbrev Matrices := (n : ℕ) → Square (depth n)

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

def systemAction : Matrices →+* Operators (gaussian I u hu) where
  toFun M n := repeatFrame I (stageAction (room n) (M n))
  map_zero' := by
    funext n
    exact ((repeatFrame I).comp (stageAction (room n))).map_zero'
  map_one' := by
    funext n
    exact ((repeatFrame I).comp (stageAction (room n))).map_one'
  map_mul' M L := by
    funext n
    exact ((repeatFrame I).comp (stageAction (room n))).map_mul' (M n) (L n)
  map_add' M L := by
    funext n
    exact ((repeatFrame I).comp (stageAction (room n))).map_add' (M n) (L n)

def productAction : Matrices →+* AddMonoid.End (Space (gaussian I u hu)) :=
  (liftEnd _).comp (systemAction I u hu)

def lengthAt (M : Matrices) (n : ℕ) :=
  size (Coords (depth n) (depth n)) (rows (M n)).range

theorem stage_length (M : Matrices) (n : ℕ) :
    size ((gaussian I u hu).V n) (systemAction I u hu M n).range = lengthAt M n :=
  (size_repeated I (stageAction (room n) (M n))).trans (matrix_length (room n) (M n))

theorem product_rank (M : Matrices) :
    Tendsto (lengthAt M) (along (gaussian I u hu))
      (𝓝 (weight (Set.range (productAction I u hu M)))) :=
  (image_limit _ (systemAction I u hu M)).congr (stage_length I u hu M)

theorem product_eq_iff (M L : Matrices) :
    productAction I u hu M = productAction I u hu L ↔
      Tendsto (lengthAt (M-L)) (along (gaussian I u hu)) (𝓝 0) := by
  have sub : productAction I u hu (M-L) =
      productAction I u hu M - productAction I u hu L := by
    apply eq_sub_iff_add_eq.mpr
    exact ((productAction I u hu).map_add' (M-L) L).symm.trans
      (congrArg (productAction I u hu) (sub_add_cancel M L))
  rw [← sub_eq_zero, ← sub]
  have e : (fun n => size ((gaussian I u hu).V n)
      (systemAction I u hu (M-L) n).range) = lengthAt (M-L) :=
    funext (stage_length I u hu (M-L))
  rw [← e]
  exact liftEnd_zero_iff _ (systemAction I u hu (M-L))

#print axioms product_rank
#print axioms product_eq_iff

end Graviterra.MatrixCuts
