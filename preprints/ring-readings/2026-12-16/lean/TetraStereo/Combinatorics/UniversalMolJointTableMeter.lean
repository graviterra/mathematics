import TetraStereo.Combinatorics.UniversalMolJointIndexMeter
import TetraStereo.Combinatorics.UniversalMolJointPose

/-!
# Materialize squared distances, determinants and axial data

Each nested vector is filled once. Retrieval of an expression
reference takes a bounded number of indexed reads. A word template
may use a fixed number of arithmetic nodes per field.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonCage.Runtime Universal.Work

open Axis
variable {n : ℕ}

def grid (n k : ℕ) := loop n (loop n k) + 1

def squareM {A : Type} (f : Pair n → Meter A) : Meter (Pair n → A) :=
  (cache fun i => cache fun j => f (i,j)).localOp fun g z => g z.1 z.2

theorem squareM_out {A : Type} (f : Pair n → Meter A) :
    (squareM f).out = fun z => (f z).out := by
  simp only [squareM,Meter.localOp,cache_out]

theorem squareM_steps {A : Type} (f : Pair n → Meter A) {k : ℕ} (h : ∀ i, (f i).steps = k) :
    (squareM f).steps = grid n k := by
  exact congrArg (· + 1) (cache_steps _ fun i => cache_steps _ fun j => h (i,j))

def tableM (ts : List (Feature n × Scalar)) : Meter (Feature n → Scalar) :=
  (squareM fun i => lookupM ts (.inl i)).both
    (squareM fun i => squareM fun j => lookupM ts (.inr (i,j)))
      fun d v => Sum.elim d (fun a => v a.1 a.2)

def tableCost (n m : ℕ) := grid n (loop m 1 + 1) + grid n (grid n (loop m 1 + 1)) + 1

@[simp] theorem tableM_out (ts : List (Feature n × Scalar)) :
    (tableM ts).out = lookup ts := by
  funext i
  cases i <;> simp only [tableM,Meter.both,squareM_out,lookupM_out] <;> rfl

theorem tableM_steps (ts : List (Feature n × Scalar)) :
    (tableM ts).steps = tableCost n ts.length := by
  unfold tableM tableCost
  apply congrArg (· + 1)
  exact congrArg₂ (· + ·) (squareM_steps _ fun _ => lookupM_steps _ _)
    (squareM_steps _ fun _ => squareM_steps _ fun _ => lookupM_steps _ _)

def wordCacheM (w : Word (Fin n) Scalar) : Meter (Word (Fin n) Scalar) :=
  ((unitOp (w.d,w.h)).both (cache fun i => unitOp (w.a i)) Prod.mk).both
    ((cache fun i => unitOp (w.y i)).both (cache fun i => unitOp (w.z i)) Prod.mk)
    fun x v => ⟨x.1.1,x.1.2,x.2,v.1,v.2⟩

def wordCacheCost (n : ℕ) := 1 + loop n 1 + 1 + (loop n 1 + loop n 1 + 1) + 1

@[simp] theorem wordCacheM_out (w : Word (Fin n) Scalar) : (wordCacheM w).out = w := by
  simp only [wordCacheM,Meter.both,cache_out,unitOp]

theorem wordCacheM_steps (w : Word (Fin n) Scalar) :
    (wordCacheM w).steps = wordCacheCost n := by
  have h (f : Fin n → Scalar) : (cache fun i => unitOp (f i)).steps = loop n 1 :=
    cache_steps _ fun _ => rfl
  simp only [wordCacheM,Meter.both,h,wordCacheCost]
  rfl

assert_kernel_only squareM_out
assert_kernel_only squareM_steps
assert_kernel_only tableM_out
assert_kernel_only tableM_steps
assert_kernel_only wordCacheM_out
assert_kernel_only wordCacheM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
