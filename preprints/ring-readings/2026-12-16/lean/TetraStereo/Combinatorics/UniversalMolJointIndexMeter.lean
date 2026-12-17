import TetraStereo.Combinatorics.UniversalMolJointCartesian
import TetraStereo.Combinatorics.UniversalMolJointRecode

/-!
# Indexed access to the two tables of polynomial expressions

Materialize the inner and outer vectors. Every element pays a full
list lookup. Subsequent templates can access the references directly.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell HexagonCage.Runtime

open Axis
variable {n : ℕ} {α : Type}

def cache (f : Fin n → Meter α) : Meter (Fin n → α) :=
  let v := Vector.ofFn fun i => (f i).out
  ⟨v.get,cells (List.finRange n) (fun i => (f i).steps)⟩

theorem cache_out (f : Fin n → Meter α) :
    (cache f).out = fun i => (f i).out := by
  funext i
  exact Vector.getElem_ofFn (f := fun j => (f j).out) i.isLt

theorem cache_steps (f : Fin n → Meter α) {k : ℕ} (h : ∀ i, (f i).steps = k) :
    (cache f).steps = loop n k := by
  simp only [cache,h,cells_const,List.length_finRange]

def gridM [DecidableEq α] (ts : List (α × Scalar)) (tag : Coord (Fin n) → α) :
    Meter (Fin n → Vec Unit) :=
  cache fun i => cache fun j => lookupM ts (tag (i,j))

def gridCost (n m : ℕ) : ℕ := loop n (loop 3 (loop m 1 + 1))

theorem gridM_out [DecidableEq α] (ts : List (α × Scalar)) (tag : Coord (Fin n) → α) :
    (gridM ts tag).out = fun i j => lookup ts (tag (i,j)) := by
  simp only [gridM,cache_out,lookupM_out]

theorem gridM_steps [DecidableEq α] (ts : List (α × Scalar)) (tag : Coord (Fin n) → α) :
    (gridM ts tag).steps = gridCost n ts.length := by
  exact cache_steps _ fun _ => cache_steps _ fun _ => lookupM_steps _ _

def vectorsM (z : Bundle (Coord (Fin n))) : Meter (Fin n → Vec Unit) :=
  gridM z.terms id

@[simp] theorem vectorsM_out (z : Bundle (Coord (Fin n))) :
    (vectorsM z).out = vectors z := gridM_out _ id

theorem vectorsM_steps (z : Bundle (Coord (Fin n))) :
    (vectorsM z).steps = gridCost n z.terms.length := gridM_steps _ id

def rebuildM (z : Bundle (Slot (Fin n))) : Meter (Word (Fin n) Scalar) :=
  ((lookupM z.terms (.inl false)).both (lookupM z.terms (.inl true)) Prod.mk).both
    (gridM z.terms Sum.inr) fun s g =>
      ⟨s.1,s.2,fun i => g i 0,fun i => g i 1,fun i => g i 2⟩

def rebuildCost (n m : ℕ) :=
  (loop m 1 + 1) + (loop m 1 + 1) + 1 + gridCost n m + 1

@[simp] theorem rebuildM_out (z : Bundle (Slot (Fin n))) :
    (rebuildM z).out = rebuild z := by
  simp only [rebuildM,Meter.both,lookupM_out,gridM_out,rebuild,assemble]

theorem rebuildM_steps (z : Bundle (Slot (Fin n))) :
    (rebuildM z).steps = rebuildCost n z.terms.length := by
  simp only [rebuildM,Meter.both,lookupM_steps,gridM_steps,rebuildCost]

assert_kernel_only cache_out
assert_kernel_only cache_steps
assert_kernel_only gridM_out
assert_kernel_only gridM_steps
assert_kernel_only vectorsM_out
assert_kernel_only vectorsM_steps
assert_kernel_only rebuildM_out
assert_kernel_only rebuildM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
