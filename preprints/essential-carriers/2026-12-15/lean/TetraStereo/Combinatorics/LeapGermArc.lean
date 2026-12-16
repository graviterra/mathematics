import TetraStereo.Combinatorics.LeapGermPose

/-! # Coverage and separation on the horizontal arc -/
namespace TetraStereo.Combinatorics.Universal.LeapGerm
noncomputable section

def proj (p x y : ℝ) := gx p*x + gy p*y

theorem gx_cast (p : ℚ) : ((gx p : ℚ) : ℝ) = gx (p:ℝ) := by unfold gx; push_cast; rfl
theorem gy_cast (p : ℚ) : ((gy p : ℚ) : ℝ) = gy (p:ℝ) := by unfold gy; push_cast; rfl

theorem circle (p : ℝ) : gx p ^ 2 + gy p ^ 2 = 104 := by
  have h : 0 < 1+p^2 := by positivity
  unfold gx gy
  field_simp
  ring

theorem gx_min {p : ℝ} (hp : p ∈ arc) : 10 ≤ gx p := by
  obtain ⟨a,b⟩ := hp
  unfold gx
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem gx_strict {p : ℝ} (l : -1/5 < p) (u : p < 0) : 10 < gx p := by
  unfold gx
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

private theorem dot_identity (p q : ℝ) :
    (104-proj q (gx p) (gy p))*((1+p^2)*(1+q^2)) = 208*(q-p)^2 := by
  have a : 0 < 1+p^2 := by positivity
  have b : 0 < 1+q^2 := by positivity
  unfold proj gx gy
  field_simp
  ring

private theorem near {p q d : ℝ} (dist : |q-p| ≤ d/2) :
    104*(1-d^2/2) ≤ proj q (gx p) (gy p) := by
  have h := dot_identity p q
  have a := sq_le_sq.mpr (dist.trans (le_abs_self _))
  have b : 1 ≤ (1+p^2)*(1+q^2) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
  refine (mul_le_mul_iff_left₀ (show 0 < (1+p^2)*(1+q^2) by positivity)).mp ?_
  linarith only [h,a,mul_le_mul_of_nonneg_right b (sq_nonneg d)]

theorem far {p q d : ℝ} (hp : p ∈ arc) (hq : q ∈ arc) (hd : 0 < d)
    (dist : 15*d/16 ≤ |q-p|) : proj q (gx p) (gy p) < 104*(1-d^2) := by
  have h := dot_identity p q
  have a := sq_le_sq.mpr (show |15*d/16| ≤ |q-p| by rw [abs_of_pos (by positivity)]; exact dist)
  have bound {t : ℝ} (ht : t ∈ arc) : 1+t^2 ≤ 26/25 := by
    obtain ⟨l,u⟩ := ht
    nlinarith
  have b := mul_le_mul (bound hp) (bound hq) (by positivity) (by norm_num)
  refine (mul_lt_mul_iff_left₀ (show 0 < (1+p^2)*(1+q^2) by positivity)).mp ?_
  linarith only [h,a,mul_le_mul_of_nonneg_right b (sq_nonneg d),sq_pos_of_pos hd]

theorem proj_sq (p x y : ℝ) : proj p x y ^ 2 + (-gy p*x + gx p*y)^2 = 104*(x^2+y^2) := by
  unfold proj
  linear_combination (x^2+y^2) * circle p

theorem proj_bound (p : ℝ) {x y : ℝ} (h : x^2+y^2 ≤ 104) : proj p x y ≤ 104 := by
  nlinarith [proj_sq p x y,sq_nonneg (-gy p*x + gx p*y)]

theorem slab_bound (p : ℝ) {x y : ℝ} (h : x^2+y^2 ≤ 104) :
    (-gy p*x + gx p*y)^2 ≤ 121*104 := by
  nlinarith [proj_sq p x y,sq_nonneg (proj p x y)]

variable {n : ℕ}

theorem cover (hn : 3 ≤ n) {x y : ℝ} (hx : 10 < x) (hz : 104 ≤ x^2 + y^2) :
    ∃ i : Fin n, 104*(1-delta n^2/2) ≤ proj (param i) x y := by
  by_cases lo : y < -2
  · let i : Fin n := ⟨n-1,by omega⟩
    have ei : param i = -1/5 := by
      change -((n-1:ℕ):ℝ)*delta n = _
      rw [Nat.cast_sub (by omega),Nat.cast_one,neg_mul,(spacing hn).2.2]
      ring
    refine ⟨i,?_⟩
    rw [ei]
    norm_num [proj,gx,gy]
    nlinarith [sq_nonneg (delta n)]
  by_cases hi : 2 < y
  · let i : Fin n := ⟨0,by omega⟩
    refine ⟨i,?_⟩
    norm_num [proj,param,i,gx,gy]
    nlinarith [sq_nonneg (delta n)]
  have c : Continuous (gy (K := ℝ)) := by
    unfold gy
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
  have mem : y ∈ Set.Icc (gy (-(1:ℝ)/5)) (gy 0) := by
    norm_num [gy]
    exact ⟨le_of_not_gt lo,le_of_not_gt hi⟩
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc (by norm_num : -(1:ℝ)/5 ≤ 0) c.continuousOn mem
  obtain ⟨i,dist⟩ := nearest hn hp
  have xy : gx p ≤ x := by
    have g := circle p
    rw [e] at g
    nlinarith
  have a : 0 ≤ gx (param i) := le_trans (by norm_num) (gx_min (param_mem hn i))
  refine ⟨i,(near dist).trans ?_⟩
  unfold proj
  rw [e]
  exact add_le_add_left (mul_le_mul_of_nonneg_left xy a) _

assert_kernel_only circle
assert_kernel_only far
assert_kernel_only cover
end
end TetraStereo.Combinatorics.Universal.LeapGerm
