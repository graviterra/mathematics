import TetraStereo.Combinatorics.UniversalMolJointTableMeter
import TetraStereo.Combinatorics.UniversalMolJointUniform
import TetraStereo.Combinatorics.UniversalMolJointInverseMeter

/-!
# Cost of shared polynomial frame selection

Use the indexed observation table to build constant-size expression
templates. Materialize the result of each switch before advancing.
Every reciprocal traverses its input in full.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonCage.Runtime Universal.Work

open Axis
variable {n : ℕ}

def stitchM (c : RootCode) (d : Fin n → Scalar) (w : Option (Fin n) → Word (Fin n) Scalar) :
    List (Fin n) → Meter (Word (Fin n) Scalar)
  | [] => wordCacheM (w none)
  | i::is =>
    (stitchM c d w is).next fun tail =>
    (unitOp (d i)).next fun a =>
    (inverseM c a).next fun v =>
    wordCacheM (blend (a*v) (w (some i)) tail)

def stitchCost (c : RootCode) (d : Fin n → Scalar) : List (Fin n) → ℕ
  | [] => wordCacheCost n
  | i::is => stitchCost c d is +
      (1 + (inverseCost c (d i) + wordCacheCost n + 1) + 1) + 1

theorem stitchM_out (c : RootCode) (d : Fin n → Scalar) (w : Option (Fin n) → Word (Fin n) Scalar)
    (is : List (Fin n)) : (stitchM c d w is).out = stitch c d w is := by
  induction is with
  | nil => exact wordCacheM_out _
  | cons i is ih =>
    simp only [stitchM,Meter.next,unitOp,ih,inverseM_out,wordCacheM_out,stitch]

theorem stitchM_steps (c : RootCode) (d : Fin n → Scalar)
    (w : Option (Fin n) → Word (Fin n) Scalar) (is : List (Fin n)) :
    (stitchM c d w is).steps = stitchCost c d is := by
  induction is with
  | nil => exact wordCacheM_steps _
  | cons i is ih =>
    simp only [stitchM,Meter.next,unitOp,ih,inverseM_steps,wordCacheM_steps,stitchCost]

def rowAt (v : Feature n → Scalar) (o r i j : Fin n) : Scalar :=
  let s a b := v (.inl (a,b))
  let a k l := polarExpr s (k,o) (l,o)
  s r o * a i j - a r i * a r j

def patchAt (v : Feature n → Scalar) (o r : Fin n) (j : Option (Fin n)) :
    Word (Fin n) Scalar :=
  let s a b := v (.inl (a,b))
  let a i := polarExpr s (r,o) (i,o)
  match j with
  | some b => ⟨s r o,rowAt v o r b b,a,rowAt v o r b,fun i => v (.inr ((o,r),b,i))⟩
  | none => ⟨s r o,1,a,fun _ => 0,fun _ => 0⟩

def atlasM (c : RootCode) (v : Feature n → Scalar) : List (Fin n) → Meter (Word (Fin n) Scalar)
  | o::r::xs =>
    stitchM c (fun i => rowAt v o r i i) (patchAt v o r) (o::r::xs)
  | _ => wordCacheM frameBlank

def atlasCost (c : RootCode) (v : Feature n → Scalar) : List (Fin n) → ℕ
  | o::r::xs => stitchCost c (fun i => rowAt v o r i i) (o::r::xs)
  | _ => wordCacheCost n

theorem atlasM_out (cs : List (Constraint (Fin n))) (is : List (Fin n)) :
    (atlasM (carrier cs) (packet cs).decode is).out = universalWord cs is := by
  rcases is with _|⟨o,_|⟨r,xs⟩⟩
  · exact wordCacheM_out _
  · exact wordCacheM_out _
  rw [atlasM,stitchM_out]
  rfl

theorem atlasM_steps (c : RootCode) (v : Feature n → Scalar) (is : List (Fin n)) :
    (atlasM c v is).steps = atlasCost c v is := by
  rcases is with _|⟨o,_|⟨r,xs⟩⟩
  · exact wordCacheM_steps _
  · exact wordCacheM_steps _
  exact stitchM_steps _ _ _ _

assert_kernel_only stitchM_out
assert_kernel_only stitchM_steps
assert_kernel_only atlasM_out
assert_kernel_only atlasM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
