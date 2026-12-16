import TetraStereo.Combinatorics.UniversalTwistCone

/-!
# The angular budget for two supports

If two unit normals both read two unit rays positively in one plane,
the angles between the normals and between the rays add to less than
a straight angle. The strict inequality is expressed in cosines.
-/
namespace TetraStereo.Combinatorics.Universal.Twist.Mean
open HexagonStrip HexagonOrbit
open scoped InnerProductSpace

structure Ray (axis x : V) : Prop where
  orth : ⟪axis,x⟫_ℝ = 0
  unit : ‖x‖ = 1

variable {axis x y z m n : V}

theorem Ray.neg (h : Ray axis x) : Ray axis (-x) :=
  ⟨by rw [inner_neg_right,h.orth,neg_zero],by rw [norm_neg,h.unit]⟩

theorem plane (ne : axis ≠ 0) (hx : ⟪axis,x⟫_ℝ = 0)
    (hy : ⟪axis,y⟫_ℝ = 0) (hz : ⟪axis,z⟫_ℝ = 0) : det x y z = 0 := by
  have eq : det z x y • axis + (det axis z y • x + det axis x z • y) =
      det axis x y • z := by
    ext i
    fin_cases i <;> simp [det] <;> ring
  rw [planar_resolve ne hx hy hz,add_eq_right] at eq
  rw [show det x y z = det z x y by unfold det; ring]
  exact (smul_eq_zero.mp eq).resolve_right ne

theorem transverse (ne : axis ≠ 0) (hx : ⟪axis,x⟫_ℝ = 0)
    (hy : ⟪axis,y⟫_ℝ = 0) (hz : ⟪axis,z⟫_ℝ = 0) (o : ⟪y,z⟫_ℝ = 0) :
    ⟪x,y⟫_ℝ^2*‖z‖^2 + ⟪x,z⟫_ℝ^2*‖y‖^2 = ‖x‖^2*‖y‖^2*‖z‖^2 := by
  have g := mixed_gram x y z x y z
  rw [plane ne hx hy hz,real_inner_comm x y,real_inner_comm x z,real_inner_comm y z,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,o] at g
  linarith only [g]

theorem slope (ne : axis ≠ 0) (hx : Ray axis x) (hy : Ray axis y) (hz : Ray axis z)
    (p : 0 < ⟪x,z⟫_ℝ) (q : 0 < ⟪y,z⟫_ℝ) :
    1-⟪x,y⟫_ℝ^2 < ⟪x+y,z⟫_ℝ^2 := by
  have g := mixed_gram x y z x y z
  rw [plane ne hx.orth hy.orth hz.orth,real_inner_comm x y,real_inner_comm x z,
    real_inner_comm y z,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,hx.unit,hy.unit,hz.unit] at g
  have pos : 0 < ‖x+y‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro h
    have h' := inner_add_left x y z (𝕜:=ℝ)
    rw [h,inner_zero_left] at h'
    linarith only [p,q,h']
  rw [norm_add_sq_real,hx.unit,hy.unit] at pos
  rw [inner_add_left]
  linarith only [g,mul_pos pos (mul_pos p q)]

theorem contributes (ne : axis ≠ 0) (hx : Ray axis x) (hy : Ray axis y)
    (hm : Ray axis m) (hn : Ray axis n) (px : 0 < ⟪x,m⟫_ℝ)
    (py : 0 < ⟪y,m⟫_ℝ) (qx : 0 < ⟪x,n⟫_ℝ) (qy : 0 < ⟪y,n⟫_ℝ) :
    0 < ⟪x,y⟫_ℝ + ⟪m,n⟫_ℝ := by
  have l := slope ne hx hy hm px py
  have r := slope ne hx hy hn qx qy
  have lp : 0 < ⟪x+y,m⟫_ℝ := by rw [inner_add_left]; exact add_pos px py
  have rp : 0 < ⟪x+y,n⟫_ℝ := by rw [inner_add_left]; exact add_pos qx qy
  have both : 4*(1-⟪x,y⟫_ℝ^2) < ⟪x+y,m+n⟫_ℝ^2 := by
    rw [inner_add_right]
    rcases le_total ⟪x+y,m⟫_ℝ ⟪x+y,n⟫_ℝ with a|a
    · nlinarith only [l,mul_self_le_mul_self (show 0 ≤ 2*⟪x+y,m⟫_ℝ by linarith)
        (show 2*⟪x+y,m⟫_ℝ ≤ ⟪x+y,m⟫_ℝ + ⟪x+y,n⟫_ℝ by linarith)]
    nlinarith only [r,mul_self_le_mul_self (show 0 ≤ 2*⟪x+y,n⟫_ℝ by linarith)
      (show 2*⟪x+y,n⟫_ℝ ≤ ⟪x+y,m⟫_ℝ + ⟪x+y,n⟫_ℝ by linarith)]
  have up := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x+y) (m+n)) 2
  rw [sq_abs,mul_pow,norm_add_sq_real,norm_add_sq_real,hx.unit,hy.unit,hm.unit,hn.unit] at up
  have g : 0 < (1+⟪x,y⟫_ℝ)*(⟪x,y⟫_ℝ+⟪m,n⟫_ℝ) := by linarith only [both,up]
  have t := sq_nonneg ‖x+y‖
  rw [norm_add_sq_real,hx.unit,hy.unit] at t
  exact pos_of_mul_pos_right g (by linarith)

assert_kernel_only plane
assert_kernel_only transverse
assert_kernel_only slope
assert_kernel_only contributes
end TetraStereo.Combinatorics.Universal.Twist.Mean
