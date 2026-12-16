import TetraStereo.Combinatorics.LeapPoseGrid

/-! # Deleting a row leaves strict room for an increase in the x coordinate -/
namespace TetraStereo.Combinatorics.Universal.LeapPose
noncomputable section

variable {n : ℕ} {M p q : ℝ}

def Ext (M p : ℝ) := -1 ≤ M*p ∧ M*p ≤ 1/2

theorem scaled (hm : 4 ≤ M) (hp : p ∈ arc M) : -1 ≤ M*p ∧ M*p ≤ 0 := by
  have c : 0 < M := by linarith
  have f := mul_le_mul_of_nonneg_left hp.1 c.le
  rw [mul_neg,mul_one_div,div_self c.ne'] at f
  exact ⟨f,mul_nonpos_of_nonneg_of_nonpos c.le hp.2⟩

theorem extended (hm : 4 ≤ M) (hp : p ∈ arc M) : Ext M p := by
  obtain ⟨l,u⟩ := scaled hm hp
  exact ⟨l,by linarith⟩

theorem next_point (hn : 3 ≤ n) (hm : 4 ≤ M) : Ext M (D n M) := by
  obtain ⟨a,_,c,_⟩ := spacing hn hm
  exact ⟨by nlinarith,by linarith⟩

theorem gx_ext (hm : 4 ≤ M) (hp : Ext M p) : 1 ≤ gx M p ∧ S M - 4 ≤ gx M p^2 := by
  have k : M*(M-gx M p)*(1+p^2) = 2*(M*p)*(M*p+1) := by
    unfold gx
    field_simp
    ring
  obtain ⟨l,u⟩ := hp
  have b : 2*(M*p)*(M*p+1) ≤ 3/2 := by nlinarith
  have r : M*(M-gx M p) ≤ 3/2 := by
    apply (mul_le_mul_iff_left₀ (show 0 < 1+p^2 by positivity)).mp
    rw [k]
    exact b.trans (by nlinarith)
  constructor
  · by_contra! lt
    nlinarith
  unfold S
  nlinarith [sq_nonneg (M-gx M p)]

private theorem span (hm : 4 ≤ M) (hp : Ext M p) (hq : q ∈ arc M) :
    2*S M*(q-p)^2 < 5 := by
  obtain ⟨l,u⟩ := hp
  obtain ⟨a,b⟩ := scaled hm hq
  have h : |M*(q-p)| ≤ 3/2 := by rw [abs_le]; constructor <;> linarith
  have k := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [mul_pow] at k
  have h' : (q-p)^2 ≤ 9/64 := by
    have f : 16 ≤ M^2 := by nlinarith
    linarith only [k,mul_le_mul_of_nonneg_right f (sq_nonneg (q-p))]
  unfold S
  linarith only [k,h']

private theorem denom (hm : 4 ≤ M) (hp : Ext M p) : 1+p^2 ≤ 17/16 := by
  obtain ⟨a,b⟩ := hp
  have h : |M*p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have k := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [mul_pow] at k
  have f : 16 ≤ M^2 := by nlinarith
  linarith only [k,mul_le_mul_of_nonneg_right f (sq_nonneg p)]

theorem far (hn : 3 ≤ n) (hm : 4 ≤ M) (hp : Ext M p) (hq : q ∈ arc M)
    (dist : D n M ≤ |q-p|) :
    S M-5 < proj M q (gx M p) (gy M p) ∧
    proj M q (gx M p) (gy M p) < S M*(1-9/8*D n M^2) := by
  have hd := (spacing hn hm).1
  have s : 0 < S M := by linarith [sizeS hm]
  have h := dot_identity M p q
  have a := sq_le_sq.mpr (show |D n M| ≤ |q-p| by rw [abs_of_pos hd]; exact dist)
  have b := mul_le_mul (denom hm hp) (denom hm (extended hm hq)) (by positivity) (by norm_num)
  have c : 1 ≤ (1+p^2)*(1+q^2) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
  have d : 9/8*D n M^2*((1+p^2)*(1+q^2)) < 2*(q-p)^2 :=
    by linarith only [a,mul_le_mul_of_nonneg_left b (sq_nonneg (D n M)),sq_pos_of_pos hd]
  constructor <;> apply (mul_lt_mul_iff_left₀ (show 0 < (1+p^2)*(1+q^2) by positivity)).mp
  · linarith only [h,span hm hp hq,c]
  linarith only [h,mul_lt_mul_of_pos_left d s]

assert_kernel_only gx_ext
assert_kernel_only far
end
end TetraStereo.Combinatorics.Universal.LeapPose
