import TetraStereo.Combinatorics.LeapPoseFrame
import TetraStereo.Combinatorics.LeapPoseDelete

/-! # Exact correspondence with one unit normal for the whole family -/
namespace TetraStereo.Combinatorics.Universal.LeapPose
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {M R t : ℝ}

def Test (M u t : ℝ) (j : Row n) (m : V) :=
  Pose.Relax.Accepts (axis M j) (fun _ => ray M j) m u t false

theorem test_iff (h : Good n M R t) (j : Row n) (m : V) :
    Test M (1/(R+1)) t j m ↔
      Sphere R (toPoint R m) ∧ Pass M R t (toPoint R m) j := by
  have hr : 0 < R+1 := by linarith [h.low,sizeS h.size]
  rw [Test,accepts_iff hr t _ _ _ (frame M j).1]
  rcases j with _|_|i
  · norm_num [Pass,Carrier,norm3,ip,axis,ray,toPoint,Matrix.cons_val_two]
  · norm_num [Pass,Carrier,norm3,ip,axis,ray,toPoint,Matrix.cons_val_two]
  obtain ⟨a,b,_⟩ := grid_norm M i
  have ax : scale R*⟪axis M (some (some i)),m⟫_ℝ =
      proj M (param M i) (toPoint R m).x (toPoint R m).y-v n M*(toPoint R m).z := by
    simp [ip,axis,proj,toPoint]
    ring
  have cy : scale R*⟪m,ray M (some (some i))⟫_ℝ =
      v n M*proj M (param M i) (toPoint R m).x (toPoint R m).y+S M*(toPoint R m).z := by
    simp [ip,ray,proj,toPoint]
    ring
  rw [a,b,ax,cy]
  rfl

theorem no_common (h : Good n M R t) : ¬ ∃ m : V, ∀ j : Row n, Test M (1/(R+1)) t j m := by
  rintro ⟨m,f⟩
  exact impossible h (toPoint R m) ((test_iff h none m).mp (f none)).1
    (fun j => ((test_iff h j m).mp (f j)).2)

theorem omission (h : Good n M R t) (i : Row n) :
    ∃ m : V, ‖m‖^2 = 1 ∧ ¬ Test M (1/(R+1)) t i m ∧
      ∀ j : Row n, j ≠ i → Test M (1/(R+1)) t j m := by
  obtain ⟨P,sp,yes⟩ := deletion h i
  have hr : 0 < R+1 := by linarith [h.low,sizeS h.size]
  have ok (j : Row n) (ne : j ≠ i) : Test M (1/(R+1)) t j (direction R P) := by
    rw [test_iff h,rescale hr]
    exact ⟨sp,yes j ne⟩
  refine ⟨direction R P,by rw [unit_iff hr,rescale hr]; exact sp,?_,ok⟩
  intro all
  exact no_common h ⟨direction R P,fun j => if e : j = i then e.symm ▸ all else ok j e⟩

assert_kernel_only test_iff
assert_kernel_only no_common
assert_kernel_only omission
end
end TetraStereo.Combinatorics.Universal.LeapPose
