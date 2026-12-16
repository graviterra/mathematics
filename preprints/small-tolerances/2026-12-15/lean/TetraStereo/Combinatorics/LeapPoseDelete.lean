import TetraStereo.Combinatorics.LeapPoseAdjust

/-! # The last anchor and the deletion theorem in scaled coordinates -/
namespace TetraStereo.Combinatorics.Universal.LeapPose
noncomputable section

variable {n : ℕ} {M R t x q : ℝ}

theorem cut_two (h : Good n M R t) (hq : q ∈ arc M)
    (hx : 0 ≤ x) (ex : x^2 = R-3) : Cut n M R t (proj M q x 0) 2 := by
  have s := sizeS h.size
  obtain ⟨a,b,_⟩ := spacing h.count h.size
  have near : R ≤ S M+1 := by nlinarith [h.high]
  have le : x ≤ M := by unfold S at near; nlinarith [h.size]
  have lo : S M-3 ≤ proj M q x 0 := by
    unfold proj
    linarith only [mul_le_mul_of_nonneg_right (le.trans (gx_min h.size hq)) hx,h.low,ex]
  have hi : proj M q x 0 ≤ S M := by
    unfold proj
    linarith only [circle M q,sq_nonneg (gy M q),sq_nonneg (x-gx M q),near,ex]
  obtain ⟨l,u,_⟩ := tilt h.count h.size
  have wL : 2/3 ≤ w n M := by unfold w; nlinarith
  apply cut_of_bounds h
  · linarith
  · linarith only [mul_le_mul_of_nonneg_left wL (by linarith : 0 ≤ S M),l,hi]
  linarith only [mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ v n M),s]

theorem delete_z (h : Good n M R t) :
    ∃ P : Point, Sphere R P ∧ ∀ r : Row n, r ≠ some none → Pass M R t P r := by
  let x := Real.sqrt (R-3)
  have hr : 0 < R-3 := by linarith [h.low,sizeS h.size]
  have hx : 0 < x := Real.sqrt_pos.mpr hr
  have ex : x^2 = R-3 := Real.sq_sqrt hr.le
  refine ⟨⟨x,0,2⟩,by simp only [Sphere]; linarith,?_⟩
  rintro (_|_|i) ne
  · exact ⟨by norm_num,hx,by change t*(R+1) ≤ x^2; linarith [h.low,(cap h).1]⟩
  · exact (ne rfl).elim
  exact cut_two h (param_mem h.count h.size i) hx.le ex

theorem deletion (h : Good n M R t) (i : Row n) :
    ∃ P : Point, Sphere R P ∧ ∀ r : Row n, r ≠ i → Pass M R t P r := by
  rcases i with _|_|j
  · exact delete_y h
  · exact delete_z h
  exact delete_grid h j

assert_kernel_only deletion
end
end TetraStereo.Combinatorics.Universal.LeapPose
