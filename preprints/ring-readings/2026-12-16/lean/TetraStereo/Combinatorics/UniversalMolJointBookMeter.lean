import TetraStereo.Combinatorics.UniversalMolJointFlatMeter
import TetraStereo.Combinatorics.UniversalMolJointAtlasMeter
import TetraStereo.Combinatorics.UniversalMolJointRanksMeter

/-!
# Accounting for the finite catalogue including simultaneous decoding

Materialize all feature expressions and the final word. Recompute
the cut coefficients in the independent rank-filtering subroutine.
Only one tuple fold and one final two-coordinate projection are used.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonCage.Runtime Universal.Work

open Axis
variable {n : ℕ}

def reciprocalM (c : RootCode) (e : Scalar) : Meter Scalar :=
  (unitOp e).next fun
    | .rat q => unitOp (.rat q⁻¹)
    | a => inverseM c a

def reciprocalCost (c : RootCode) (e : Scalar) : ℕ :=
  1 + (match e with
       | .rat _ => 1
       | _ => inverseCost c e) + 1

theorem reciprocalM_out (c : RootCode) (e : Scalar) :
    (reciprocalM c e).out = reciprocal c e := by
  cases e <;> simp only [reciprocalM,unitOp,Meter.next,inverseM_out,reciprocal]

theorem reciprocalM_steps (c : RootCode) (e : Scalar) :
    (reciprocalM c e).steps = reciprocalCost c e := by
  cases e <;> simp only [reciprocalM,unitOp,Meter.next,inverseM_steps,reciprocalCost]

def fillM (is : List (Fin n)) (g : Formula Unit) (v : Feature n → Scalar) : Meter (Book n) :=
  ((cutCoeffsM g).both (Sheets.scalarRanksM g) Prod.mk).next fun a =>
    let c : RootCode := (a.1,0)
    (atlasM c v is).next fun w =>
      (reciprocalM c w.d).both (reciprocalM c w.h) fun r s => ⟨a.1,a.2,w,r,s⟩

def fillCost (is : List (Fin n)) (g : Formula Unit) (v : Feature n → Scalar) : ℕ :=
  let c : RootCode := (cutCoeffs g,0)
  let w := (atlasM c v is).out
  cutCoeffsCost g + Sheets.scalarRanksCost g + 1 +
    (atlasCost c v is + (reciprocalCost c w.d + reciprocalCost c w.h + 1) + 1) + 1

theorem fillM_steps (is : List (Fin n)) (g : Formula Unit) (v : Feature n → Scalar) :
    (fillM is g v).steps = fillCost is g v := by
  simp only [fillM,Meter.next,Meter.both,cutCoeffsM_out,cutCoeffsM_steps,
    Sheets.scalarRanksM_steps,atlasM_steps,reciprocalM_steps,fillCost]

theorem fillM_out (cs : List (Constraint (Fin n))) :
    (fillM (List.finRange n) (support cs) (packet cs).decode).out = book cs := by
  simp only [fillM,Meter.next,Meter.both,cutCoeffsM_out,Sheets.scalarRanksM_out,reciprocalM_out]
  rw [show (cutCoeffs (support cs),0) = carrier cs from rfl,atlasM_out]
  rfl

abbrev Names (n : ℕ) := Coord (Fin n)

def renderM (is : List (Fin n)) (xs : List (Names n)) (f : Formula (Names n))
    (js : List (Feature n)) :=
  (Sheets.flattenM xs f feature js).next fun a =>
    (((Sheets.shadowM xs f a.probe 0).next (fun g => atIndexM g 0)).both
      (tableM a.terms) Prod.mk).next fun b => fillM is b.1 b.2

def renderCost (is : List (Fin n)) (xs : List (Names n)) (f : Formula (Names n))
    (js : List (Feature n)) :=
  let a := Sheets.flatten xs f feature js
  let g := Sheets.shadow xs f a.probe 0
  Sheets.flattenCost xs f feature js + ((Sheets.shadowCost xs f a.probe 0 +
    atIndexCost g 0 + 1 + tableCost n js.length + 1) +
      fillCost is (atIndex g 0) (lookup a.terms) + 1) + 1

theorem renderM_steps (is : List (Fin n)) (xs : List (Names n)) (f : Formula (Names n))
    (js : List (Feature n)) :
    (renderM is xs f js).steps = renderCost is xs f js := by
  simp only [renderM,Meter.next,Meter.both,Sheets.flattenM_out,Sheets.flattenM_steps,
    Sheets.shadowM_out,Sheets.shadowM_steps,atIndexM_out,atIndexM_steps,tableM_out,tableM_steps,
    fillM_steps,Sheets.flatten_length,renderCost]

theorem renderM_out (cs : List (Constraint (Fin n))) :
    (renderM (List.finRange n) (coordinates (List.finRange n)) (query cs) (labels n)).out =
      book cs := by
  simp only [renderM,Meter.next,Meter.both,Sheets.flattenM_out,Sheets.shadowM_out,
    atIndexM_out,tableM_out,Sheets.flatten_probe,Sheets.flatten_lookup]
  exact fillM_out cs

assert_kernel_only fillM_steps
assert_kernel_only reciprocalM_out
assert_kernel_only reciprocalM_steps
assert_kernel_only fillM_out
assert_kernel_only renderM_steps
assert_kernel_only renderM_out
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
