import TetraStereo.Combinatorics.UniversalMolJointMerge
import TetraStereo.Combinatorics.UniversalMolJointLinear

/-!
# Projection shortcuts preserve the arithmetic of the general construction

Repeated codes need one shared variable. A degree-one input can be
replaced by a literal, so the other input needs no new elimination.
Every branch still represents a nonnegative integer linear combination.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell

def combine (c d : RootCode) : Fork :=
  if same c d then ⟨c,.var (),.var ()⟩ else
  match linear d with
  | some q => ⟨c,.var (),.rat q⟩
  | none =>
    match linear c with
    | some q => ⟨d,.rat q,.var ()⟩
    | none => merge c d

theorem combine_spec {c d : RootCode} {x y : ℝ}
    (hx : Represents c x) (hy : Represents d y) :
    ∃ t, (combine c d).Reads x y t ∧ ∃ a b : ℕ, t = a*x+b*y := by
  unfold combine
  split
  next h =>
    obtain rfl := (same_iff _ _).mp h
    exact ⟨x,⟨hx,rfl,hx.unique hy⟩,1,0,by simp⟩
  next =>
    cases e : linear d with
    | some q => exact ⟨x,⟨hx,rfl,(linear_spec hy e).symm⟩,1,0,by simp⟩
    | none =>
      cases g : linear c with
      | some q => exact ⟨y,⟨hy,(linear_spec hx g).symm,rfl⟩,0,1,by simp⟩
      | none => exact ⟨_,merge_spec hx hy,1,(pick (graph c d)).2,by simp⟩

assert_kernel_only combine_spec
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
