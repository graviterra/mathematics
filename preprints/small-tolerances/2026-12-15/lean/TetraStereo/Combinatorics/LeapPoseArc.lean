import TetraStereo.Combinatorics.LeapPoseGrid

/-! # Every common anchor witness is cut out by some grid slab -/
namespace TetraStereo.Combinatorics.Universal.LeapPose
noncomputable section

variable {n : ℕ} {M : ℝ}

private theorem near {p q : ℝ} (hn : 3 ≤ n) (hm : 4 ≤ M) (dist : |q-p| ≤ D n M/2) :
    S M*w n M < proj M q (gx M p) (gy M p) := by
  have hd := (spacing hn hm).1
  have s : 0 < S M := by linarith [sizeS hm]
  have h := dot_identity M p q
  have a := sq_le_sq.mpr (dist.trans (le_abs_self _))
  have b : 1 ≤ (1+p^2)*(1+q^2) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
  have c : 2*(q-p)^2 < D n M^2*((1+p^2)*(1+q^2)) :=
    by linarith only [a,mul_le_mul_of_nonneg_left b (sq_nonneg (D n M)),sq_pos_of_pos hd]
  refine (mul_lt_mul_iff_left₀ (show 0 < (1+p^2)*(1+q^2) by positivity)).mp ?_
  unfold w
  linarith only [h,mul_lt_mul_of_pos_left c s]

theorem cover (hn : 3 ≤ n) (hm : 4 ≤ M) {x y : ℝ} (hx : 0 < x)
    (hy : y^2 ≤ 1) (hz : S M ≤ x^2 + y^2) :
    ∃ i : Fin n, S M*w n M < proj M (param M i) x y := by
  have mh : 0 < M := by linarith
  have c : Continuous (gy M) := by
    unfold gy
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
  have e₀ : gy M (-(1/M)) = -1 := by
    unfold gy
    rw [div_eq_iff (by positivity)]
    field_simp
    ring
  have mem : y ∈ Set.Icc (gy M (-(1/M))) (gy M 0) := by
    rw [e₀]
    norm_num [gy]
    constructor <;> nlinarith
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc
    (neg_nonpos.mpr (show 0 ≤ 1/M by positivity)) c.continuousOn mem
  obtain ⟨i,dist⟩ := nearest hn hm hp
  have xy : gx M p ≤ x := by
    have g := circle M p
    rw [e] at g
    nlinarith
  have a : 0 ≤ gx M (param M i) := mh.le.trans (gx_min hm (param_mem hn hm i))
  refine ⟨i,(near hn hm dist).trans_le ?_⟩
  unfold proj
  rw [e]
  exact add_le_add_left (mul_le_mul_of_nonneg_left xy a) _

assert_kernel_only cover
end
end TetraStereo.Combinatorics.Universal.LeapPose
