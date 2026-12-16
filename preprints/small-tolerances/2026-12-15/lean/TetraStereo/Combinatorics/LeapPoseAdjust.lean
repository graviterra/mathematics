import TetraStereo.Combinatorics.LeapPoseScalar

/-! # Adjustment of the first coordinate absorbs the radius defect -/
namespace TetraStereo.Combinatorics.Universal.LeapPose
noncomputable section

def adjust (M R p : ℝ) := Real.sqrt (gx M p^2 + (R-S M))
def witness (M R p : ℝ) : Point := ⟨adjust M R p,gy M p,1⟩

variable {n : ℕ} {M R t p q : ℝ}

theorem adjusted (h : Good n M R t) (hp : Ext M p) :
    Sphere R (witness M R p) ∧ Carrier R t (adjust M R p) ∧
    gx M p ≤ adjust M R p ∧ adjust M R p - gx M p ≤ D n M^2/16 := by
  have d := sub_nonneg.mpr h.low
  have e : adjust M R p^2 = gx M p^2 + (R-S M) := Real.sq_sqrt (by positivity)
  have a : 0 ≤ adjust M R p := Real.sqrt_nonneg _
  obtain ⟨l,s⟩ := gx_ext h.size hp
  have r : gx M p ≤ adjust M R p := by nlinarith
  refine ⟨?_,⟨by linarith,by linarith [(cap h).1]⟩,r,?_⟩
  · simp only [Sphere,witness]
    linarith only [e,circle M p]
  have b := mul_le_mul_of_nonneg_left (show 1 ≤ adjust M R p + gx M p by linarith)
    (sub_nonneg.mpr r)
  linarith only [b,e,h.high]

theorem surviving (h : Good n M R t) (hp : Ext M p) (hq : q ∈ arc M)
    (dist : D n M ≤ |q-p|) : Cut n M R t (proj M q (adjust M R p) (gy M p)) 1 := by
  obtain ⟨_,_,lx,bx⟩ := adjusted h hp
  obtain ⟨lo,hi⟩ := far h.count h.size hp hq dist
  have a : 0 ≤ gx M q := by linarith [gx_min h.size hq,h.size]
  have b : gx M q ≤ S M := by
    nlinarith [circle M q,sizeS h.size,sq_nonneg (gy M q)]
  have s : 0 ≤ S M := by linarith [sizeS h.size]
  have r := mul_le_mul b bx (sub_nonneg.mpr lx) s
  apply cut_one h
  · unfold proj at *
    linarith only [lo,mul_le_mul_of_nonneg_left lx a]
  unfold proj w at *
  linarith only [hi,r,mul_nonneg s (sq_nonneg (D n M))]

theorem delete_y (h : Good n M R t) :
    ∃ P : Point, Sphere R P ∧ ∀ r : Row n, r ≠ none → Pass M R t P r := by
  have hp := next_point h.count h.size
  obtain ⟨sp,ca,_⟩ := adjusted h hp
  refine ⟨witness M R (D n M),sp,?_⟩
  rintro (_|_|i) ne
  · exact (ne rfl).elim
  · exact ⟨by norm_num [witness],ca⟩
  have q := param_mem h.count h.size i
  exact surviving h hp q (by linarith [q.2,neg_le_abs (param M i-D n M)])

theorem delete_grid (h : Good n M R t) (i : Fin n) :
    ∃ P : Point, Sphere R P ∧ ∀ r : Row n, r ≠ some (some i) → Pass M R t P r := by
  have pi' := param_mem h.count h.size i
  have hp := extended h.size pi'
  obtain ⟨sp,ca,_⟩ := adjusted h hp
  refine ⟨witness M R (param M i),sp,?_⟩
  rintro (_|_|j) ne
  · refine ⟨?_,ca⟩
    have c := circle M (param M i)
    unfold S at c
    simp only [witness]
    nlinarith [h.size,gx_min h.size pi']
  · exact ⟨by norm_num [witness],ca⟩
  exact surviving h hp (param_mem h.count h.size j)
    (separated h.count h.size (by intro e; exact ne (by rw [e])))

assert_kernel_only surviving
assert_kernel_only delete_grid
assert_kernel_only delete_y
end
end TetraStereo.Combinatorics.Universal.LeapPose
