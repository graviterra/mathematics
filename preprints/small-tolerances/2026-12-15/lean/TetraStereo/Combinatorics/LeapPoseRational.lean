import TetraStereo.Combinatorics.LeapPoseWindow

/-! # Rational grids throughout an explicit interval of tolerances

Taking the grid radius slightly below the target avoids a limiting argument
on probe space. The allowed distance to the target depends on the grid size.
-/
namespace TetraStereo.Combinatorics.Universal.LeapPose
noncomputable section

variable {n : ℕ} {R t u : ℝ}

private theorem rational_grid (hn : 3 ≤ n) (hr : 99 ≤ R) :
    ∃ M : ℚ, 4 ≤ (M:ℝ) ∧ S (M:ℝ) ≤ R ∧ R ≤ S (M:ℝ) + D n (M:ℝ)^2/16 := by
  let a := Real.sqrt (R-1)
  have e : a^2 = R-1 := Real.sq_sqrt (by linarith)
  have ha : 9 ≤ a := by nlinarith [show 0 ≤ a from Real.sqrt_nonneg _]
  obtain ⟨hd,hb,_⟩ := spacing hn (by linarith : 4 ≤ a)
  have ap : 0 < a := by linarith
  let z := D n a^2/(64*a)
  have hz : 0 < z := by unfold z; positivity
  have ez : z*(64*a) = D n a^2 := div_mul_cancel₀ _ (by positivity)
  have bz : z ≤ 1 := by unfold z; rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨M,ml,mu⟩ := exists_rat_btwn (by linarith : a-z < a)
  have hm : 4 ≤ (M:ℝ) := by linarith
  have ns : (3:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ)-1 := by linarith
  have mp : 0 < (M:ℝ) := by linarith
  have d : D n a ≤ D n (M:ℝ) :=
    one_div_le_one_div_of_le (by positivity : 0 < (M:ℝ)*((n:ℝ)-1))
      (mul_le_mul_of_nonneg_right mu.le np.le)
  have f : (a-(M:ℝ))*(a+(M:ℝ)) ≤ z*(2*a) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) hz.le
  refine ⟨M,hm,?_,?_⟩ <;> unfold S <;> nlinarith

theorem small_window (hn : 3 ≤ n) (ht : 0 < t) (bt : t < 1) (hu : 0 < u)
    (bu : u ≤ (1-t)/100) :
    ∃ (M : ℚ) (R : ℝ), Good n M R t ∧ u = 1/(R+1) := by
  let R := 1/u-1
  have r : R+1 = 1/u := sub_add_cancel _ _
  have L : 100 ≤ (1-t)*(R+1) := by
    rw [r,← mul_div_assoc,le_div_iff₀ hu]
    linarith
  have rp : 0 < R+1 := by rw [r]; positivity
  have hr : 99 ≤ R := by nlinarith
  obtain ⟨M,hm,lo,hi⟩ := rational_grid hn hr
  have s := sizeS hm
  obtain ⟨hd,hb,_⟩ := spacing hn hm
  have rr : R+1 ≤ S (M:ℝ)+2 := by nlinarith
  refine ⟨M,R,⟨hn,hm,lo,hi,ht,?_⟩,by rw [r,one_div_one_div]⟩
  have b : 100 ≤ (1-t)*(S (M:ℝ)+2) := L.trans
    (mul_le_mul_of_nonneg_left rr (sub_nonneg.mpr bt.le))
  have p : 0 ≤ S (M:ℝ)+16 := by linarith
  have c := mul_le_mul_of_nonneg_right b p
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rr ht.le) p).trans
    (by linarith only [s,c])

assert_kernel_only small_window
end
end TetraStereo.Combinatorics.Universal.LeapPose
