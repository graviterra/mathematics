import TetraStereo.Combinatorics.LeapCollisionCurve

namespace TetraStereo.Combinatorics.Universal.Collision
open Filter Topology
open scoped InnerProductSpace
noncomputable section

/-! The Fréchet derivative of any affine reading and of the same reading
augmented by all squared lengths. The latter tests tangency at the same time. -/

variable {I : Type} [Fintype I] {d : ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Reading (I : Type) [Fintype I] (d : ℕ)
    (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  offset : Y
  linear : Grid I d →L[ℝ] Y

def lengths (p : Pose I d) : I → ℝ := fun i => ‖p i‖^2

def normalPart (p v : Pose I d) : I → ℝ := fun i => 2*⟪p i,v i⟫_ℝ

omit [Fintype I] in
theorem projector_line (p v : Pose I d) (t : ℝ) :
    projector (p+t • v) = projector p + t • variation p v + t^2 • projector v := by
  funext i j k
  simp only [projector,variation,Pi.add_apply,Pi.smul_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul]
  ring

omit [Fintype I] in
theorem lengths_line (p v : Pose I d) (t : ℝ) :
    lengths (p+t • v) = lengths p + t • normalPart p v + t^2 • lengths v := by
  funext i
  simp only [lengths,normalPart,Pi.add_apply,Pi.smul_apply,smul_eq_mul,norm_add_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem projector_smooth : ContDiff ℝ 1 (projector (I := I) (d := d)) := by
  have h (i : I) (j : Fin d) : ContDiff ℝ 1 (fun p : Pose I d => p i j) :=
    (contDiff_apply ℝ ℝ j).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff.comp
        (contDiff_apply ℝ (Axis d) i))
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    contDiff_pi.mpr fun k => (h i j).mul (h i k)

theorem lengths_smooth : ContDiff ℝ 1 (lengths (I := I) (d := d)) :=
  contDiff_pi.mpr fun i => (contDiff_apply ℝ (Axis d) i).norm_sq ℝ

theorem quadratic_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Y} (hg : ContDiff ℝ 1 g) (p v : E) (a b : Y)
    (h : ∀ t : ℝ, g (p + t • v) = g p + t • a + t^2 • b) :
    fderiv ℝ g p v = a := by
  have l : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have z : HasFDerivAt g (fderiv ℝ g p) ((fun t : ℝ => p + t • v) 0) := by
    simpa using (hg.differentiable one_ne_zero p).hasFDerivAt
  have f : HasDerivAt (fun t : ℝ => g (p + t • v)) (fderiv ℝ g p v) 0 :=
    z.comp_hasDerivAt 0 l
  have d₂ : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).pow 2
  apply f.unique
  simp_rw [h]
  simpa using ((((hasDerivAt_id' (0:ℝ)).smul_const a).const_add (g p)).add (d₂.smul_const b))

namespace Reading

variable (M : Reading I d Y)

def observe (p : Pose I d) := M.offset + M.linear (projector p)
def joint (p : Pose I d) := (M.observe p,lengths p)

theorem smooth : ContDiff ℝ 1 M.observe :=
  contDiff_const.add (M.linear.contDiff.comp projector_smooth)

theorem joint_smooth : ContDiff ℝ 1 M.joint := M.smooth.prodMk lengths_smooth

theorem line (p v : Pose I d) (t : ℝ) :
    M.observe (p+t • v) =
      M.observe p + t • M.linear (variation p v) + t^2 • M.linear (projector v) := by
  simp only [observe,projector_line,map_add,map_smul,add_assoc]

theorem derivative (p v : Pose I d) :
    fderiv ℝ M.observe p v = M.linear (variation p v) :=
  quadratic_deriv M.smooth p v _ _ (M.line p v)

theorem joint_derivative (p v : Pose I d) :
    fderiv ℝ M.joint p v = (fderiv ℝ M.observe p v,normalPart p v) := by
  rw [M.derivative]
  apply quadratic_deriv M.joint_smooth p v _ (M.linear (projector v),lengths v)
  intro t
  exact Prod.ext (M.line p v t) (lengths_line p v t)

theorem secant (p v : Pose I d) (t : ℝ) :
    M.observe (curve p v t) - M.observe (curve p v (-t)) = (2*t) • fderiv ℝ M.observe p v := by
  rw [observe,observe,add_sub_add_left_eq_sub,← map_sub,exact_secant,map_smul,M.derivative]

end Reading
assert_kernel_only Reading.derivative
assert_kernel_only Reading.joint_derivative
assert_kernel_only Reading.secant

end
end TetraStereo.Combinatorics.Universal.Collision
