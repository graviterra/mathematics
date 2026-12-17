import TetraStereo.Combinatorics.UniversalMolJointAxialLaw

/-!
# Cartesian coordinates from axial readings

Here d is the squared axis length and h the squared length of a
reference normal. The determinant scaling is positive, so the signs
of all oriented volumes can be checked before decoding.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
open HexagonStrip
open scoped InnerProductSpace

noncomputable def point (d h a y z : ℝ) : V :=
  !₂[a / Real.sqrt d, y / (Real.sqrt d * Real.sqrt h), z / Real.sqrt h]

theorem point_dot {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (a y z b v w : ℝ) :
    ⟪point d h a y z,point d h b v w⟫_ℝ = (a*b + (y*v+d*z*w)/h)/d := by
  simp [point,PiLp.inner_apply,Fin.sum_univ_succ,div_mul_div_comm,← sq,mul_pow,
    Real.sq_sqrt hd.le,Real.sq_sqrt hh.le]
  field_simp

theorem point_det {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (a y z b v w c e f : ℝ) :
    det (point d h a y z) (point d h b v w) (point d h c e f) =
      det !₂[a,y,z] !₂[b,v,w] !₂[c,e,f] / (d*h) := by
  calc
    _ = det !₂[a,y,z] !₂[b,v,w] !₂[c,e,f] / ((Real.sqrt d)^2*(Real.sqrt h)^2) := by
      simp [det,point,Matrix.cons_val_two]
      ring
    _ = _ := by rw [Real.sq_sqrt hd.le,Real.sq_sqrt hh.le]

theorem point_sub (d h a y z b v w : ℝ) :
    point d h a y z - point d h b v w = point d h (a-b) (y-v) (z-w) := by
  ext i
  fin_cases i <;> simp [point,sub_div]

theorem point_zero (d h : ℝ) : point d h 0 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [point]

assert_kernel_only point_dot
assert_kernel_only point_det
assert_kernel_only point_sub
assert_kernel_only point_zero

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
