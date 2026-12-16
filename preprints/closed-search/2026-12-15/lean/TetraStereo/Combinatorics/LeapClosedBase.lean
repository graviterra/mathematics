import TetraStereo.Combinatorics.LeapGapResults
import TetraStereo.Combinatorics.UniversalPatchPair
import TetraStereo.Combinatorics.UniversalPatchBoundary

/-! # The integer comparison rows as real Euclidean half-spaces
The same unnormalized coefficients and the same signed square root occur
on both sides. No division by an individual normal is needed. -/

namespace TetraStereo.Combinatorics.Gap
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Axis.vec (a : Axis) : V := !₂[(a.x:ℝ),a.y,a.z]

def Plane.height (a : Plane) (e : ℝ) : ℝ := (side a.positive:ℝ)*√(a.offset e)

def Plane.face (a : Plane) (e : ℝ) : Universal.Patch.Face := ⟨a.n.vec,a.height e⟩

def Fits (xs : List Plane) (e : ℝ) (m : V) :=
  ‖m‖^2 = 1 ∧ ∀ r ∈ xs, r.height e ≤ ⟪r.n.vec,m⟫_ℝ

theorem fits_face (xs : List Plane) (e : ℝ) (m : V) :
    Fits xs e m ↔ Universal.Patch.Feasible (xs.map (fun a => a.face e)) m := by
  simp [Fits,Universal.Patch.Feasible,Universal.Patch.Pass,Universal.Patch.Face.Pass,Plane.face]

theorem Axis.vec_dot (a b : Axis) : (a.dot b:ℝ) = ⟪a.vec,b.vec⟫_ℝ := by
  norm_num [dot,vec,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
  ring

theorem Axis.vec_cross (a b : Axis) : (a.cross b).vec = cp a.vec b.vec := by
  ext i
  fin_cases i <;> norm_num [cp,vec,cross,Matrix.cons_val_two]

theorem Pair.det_eq (p : Pair) : (p.D:ℝ) = ‖cp p.f.n.vec p.j.n.vec‖^2 := by
  rw [D,Axis.vec_dot,w,Axis.vec_cross,real_inner_self_eq_norm_sq]

theorem Pair.det_pos (p : Pair) : 0 < p.D ↔ cp p.f.n.vec p.j.n.vec ≠ 0 := by
  rw [← Int.cast_pos (R := ℝ),det_eq,sq_pos_iff,norm_ne_zero_iff]

assert_kernel_only fits_face
assert_kernel_only Axis.vec_dot
assert_kernel_only Axis.vec_cross
assert_kernel_only Pair.det_eq
assert_kernel_only Pair.det_pos
end
end TetraStereo.Combinatorics.Gap
