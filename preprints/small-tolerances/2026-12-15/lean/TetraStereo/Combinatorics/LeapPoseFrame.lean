import TetraStereo.Combinatorics.LeapPoseScale
import TetraStereo.Combinatorics.UniversalPoseGridRational

/-! # Nonzero rational perpendicular probe pairs before normalization -/
namespace TetraStereo.Combinatorics.Universal.LeapPose
open HexagonStrip
open Pose.Grid (IsRatVec)
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {M R t : ℝ}

def axis (M : ℝ) : Row n → V
  | none => !₂[0,1,0]
  | some none => !₂[0,0,1]
  | some (some i) => !₂[gx M (param M i),gy M (param M i),-v n M]

def ray (M : ℝ) : Row n → V
  | none | some none => !₂[1,0,0]
  | some (some i) => !₂[v n M*gx M (param M i),v n M*gy M (param M i),S M]

private theorem rational_triple (x y z : ℚ) : IsRatVec !₂[(x:ℝ),(y:ℝ),(z:ℝ)] := by
  intro j
  fin_cases j
  · exact ⟨x,rfl⟩
  · exact ⟨y,rfl⟩
  exact ⟨z,rfl⟩

theorem rational (M : ℚ) (i : Row n) :
    IsRatVec (axis (M:ℝ) i) ∧ IsRatVec (ray (M:ℝ) i) := by
  rcases i with _|_|j
  · exact ⟨by simpa [axis] using rational_triple 0 1 0,
      by simpa [ray] using rational_triple 1 0 0⟩
  · exact ⟨by simpa [axis] using rational_triple 0 0 1,
      by simpa [ray] using rational_triple 1 0 0⟩
  constructor
  · simpa [axis,gx,gy,param,v,w,S,D] using
      rational_triple (gx M (param M j)) (gy M (param M j)) (-v n M)
  simpa [ray,gx,gy,param,v,w,S,D] using
    rational_triple (v n M*gx M (param M j)) (v n M*gy M (param M j)) (S M)

theorem grid_norm (M : ℝ) (j : Fin n) :
    ‖axis M (some (some j))‖^2 = S M+v n M^2 ∧
    ‖ray M (some (some j))‖^2 = S M*(v n M^2+S M) ∧
    ⟪axis M (some (some j)),ray M (some (some j))⟫_ℝ = 0 := by
  rw [norm3,norm3,ip]
  norm_num [axis,ray,Matrix.cons_val_two]
  have c := circle M (param M j)
  refine ⟨?_,?_,?_⟩
  · linarith only [c]
  · linear_combination v n M^2*c
  linear_combination v n M*c

theorem frame (M : ℝ) (i : Row n) :
    axis M i ≠ 0 ∧ ray M i ≠ 0 ∧ ⟪axis M i,ray M i⟫_ℝ = 0 := by
  have nz {a : V} (p : 0 < ‖a‖^2) : a ≠ 0 := by rintro rfl; simp at p
  rcases i with _|_|j
  · refine ⟨nz ?_,nz ?_,?_⟩ <;> norm_num [norm3,ip,axis,ray,Matrix.cons_val_two]
  · refine ⟨nz ?_,nz ?_,?_⟩ <;> norm_num [norm3,ip,axis,ray,Matrix.cons_val_two]
  obtain ⟨a,b,c⟩ := grid_norm M j
  exact ⟨nz (by rw [a,S]; positivity),nz (by rw [b,S]; positivity),c⟩

assert_kernel_only frame
assert_kernel_only rational
end
end TetraStereo.Combinatorics.Universal.LeapPose
