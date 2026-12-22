import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTriCoefficient
import TetraStereo.Engine.RingRotorRefTriHidden

/-!
# An entire refocusing linearization with only one truly hidden direction
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Refocus
open scoped InnerProductSpace Real
open Real (sin cos)
namespace Triangle


/-- Every amplitude is covered and the divided reading is continuous
at zero. The first nonzero coefficient is negative. -/
theorem cubic_reading (k : ℝ) : ∃ g : ℝ → ℝ, Continuous g ∧
    g 0 = -(15*π/4) ∧ ∀ s : ℝ,
      ((spec k).complete.atTime π (0,s • a)).1 0 = s^3 * g s := by
  let hc := (spec k).complete
  have ha := mixed_analytic sites singleEdge (base k)
  have c := mixed_cubic sites singleEdge (base k)
  have hw : sin 0 • a = 0 := by simp
  have hz := c.coefficient_zero hc ha (probe k) hw π
  have hg := c.coefficient_continuous hc ha (probe k) π
  refine ⟨_,hg.neg,congrArg Neg.neg (hz.trans signal),fun s => ?_⟩
  have hp := c.exact_reading hc ha (spec k).work Real.pi_pos.le
    (probe k) hw (by simp) s
  simp only [Real.cos_pi,Real.cos_zero,neg_smul,one_smul,inner_neg_left,a_read] at hp
  simp only [Real.cos_zero,one_smul,mul_neg]
  exact (neg_eq_iff_eq_neg.mp hp)

theorem first_killed (k : ℝ) :
    verticalBlock (spec k).complete π (0,0) a = 0 := by
  have c := mixed_cubic sites singleEdge (base k)
  have hv := divided_linear (spec k).complete (mixed_analytic _ _ _) c.still (probe k)
    (by simp) (c.derivative (spec k).regular) π
  simpa [divided_zero] using hv

theorem second_hidden (p : Plane) :
    ((spec 3).complete.atTime π (0,p)).1 1 = 0 := by
  have e := ((spec 3).axis _ _ (resonant (by norm_num) sine3)).reads sine3 _ _
    ((spec 3).complete.run (0,p))
  rw [(spec 3).complete.start,b_read] at e
  simpa [Complete.atTime] using e

theorem all_killed (p : Plane) : verticalBlock (spec 3).complete π (0,0) p = 0 := by
  let hc := (spec 3).complete
  have hx := (mixed_cubic sites singleEdge (base 3)).still
  have hr := reciprocity hc (spec 3).regular (spec 3).work π (0,0) a p
  rw [still hc (spec 3).regular hx] at hr
  have hv : Endpoint.rev ((0:Plane),0) = (0,0) := by simp [Endpoint.rev]
  rw [hv,first_killed,inner_zero_left,real_inner_comm,a_read] at hr
  have ds := (innerSL ℝ b).hasFDerivAt.comp_hasDerivAt 0
    (derivative_arrive hc (spec 3).regular π 0 0 p 0)
  have he : (fun s : ℝ => ⟪b,arrive hc π 0 0 p s⟫_ℝ) = fun _ => 0 := by
    ext s
    rw [b_read]
    exact second_hidden _
  change HasDerivAt (fun s : ℝ => ⟪b,arrive hc π 0 0 p s⟫_ℝ) _ 0 at ds
  rw [he] at ds
  have hj := ds.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  simp only [innerSL_apply_apply,b_read,zero_smul,zero_add] at hj
  rw [split_coord (verticalBlock hc π (0,0) p),hr,hj,zero_smul,zero_smul,zero_add]

end Triangle

assert_kernel_only Triangle.cubic_reading
assert_kernel_only Triangle.first_killed
assert_kernel_only Triangle.second_hidden
assert_kernel_only Triangle.all_killed

end TetraStereo.Engine.RingSaddle.Passage
end
