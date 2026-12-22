import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSquare

/-!
# The time-π phase map of the 3,4,5 square

The reflection exchanging 0 with 1 and 2 with 3 fixes the frequency-four
mode and reverses both odd modes. The zero mode contributes a uniform
translation by π times the mean launch velocity.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square.Half

open Real

section Maps

variable (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Reflection across the midpoints of edges 0 and 2. -/
def flip : Positions 4 Y →L[ℝ] Positions 4 Y :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod 4 => Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => PiLp.proj 2 (fun _ : ZMod 4 => Y) (1-i))

/-- Orthogonal projection onto rigid translations. -/
def mean : Positions 4 Y →L[ℝ] Positions 4 Y :=
  let r := PiLp.proj (𝕜 := ℝ) 2 (fun _ : ZMod 4 => Y)
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod 4 => Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ => (4:ℝ)⁻¹ • (r 0 + r 1 + r 2 + r 3))

/-- Reflection of both phase components, with free centre-of-mass drift. -/
def step : Positions 4 Y × Positions 4 Y →L[ℝ] Positions 4 Y × Positions 4 Y :=
  let x := ContinuousLinearMap.fst ℝ (Positions 4 Y) (Positions 4 Y)
  let p := ContinuousLinearMap.snd ℝ (Positions 4 Y) (Positions 4 Y)
  ((flip Y).comp x + π • (mean Y).comp p).prod ((flip Y).comp p)

end Maps

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem flip_apply (x : Positions 4 Y) (i : ZMod 4) : flip Y x i = x (1-i) := rfl

theorem mean_apply (x : Positions 4 Y) (i : ZMod 4) :
    mean Y x i = (4:ℝ)⁻¹ • (x 0 + x 1 + x 2 + x 3) := rfl

theorem step_apply (x p : Positions 4 Y) :
    step Y (x,p) = (flip Y x + π • mean Y p, flip Y p) := rfl

theorem step_eq (z : Positions 4 Y × Positions 4 Y) :
    step Y z = (flip Y z.1 + π • mean Y z.2, flip Y z.2) := rfl

private theorem sites : (1:ZMod 4)-2 = 3 ∧ (1:ZMod 4)-3 = 2 := by decide

theorem total_flip (y : Y) (x : Positions 4 Y) : total y (flip Y x) = total y x := by
  simp only [total,ContinuousLinearMap.add_apply,coord_apply,flip_apply,sites,sub_zero,sub_self]
  ring

theorem even_flip (y : Y) (x : Positions 4 Y) : evenMode y (flip Y x) = evenMode y x := by
  simp only [evenMode,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,coord_apply,
    flip_apply,sites,sub_zero,sub_self]
  ring

theorem odd_flip (y : Y) (u v : ℝ) (x : Positions 4 Y) :
    oddMode y u v (flip Y x) = -oddMode y u v x := by
  simp only [oddMode,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,coord_apply,flip_apply,sites,sub_zero,sub_self]
  ring

theorem total_mean (y : Y) (x : Positions 4 Y) : total y (mean Y x) = total y x := by
  simp only [total,ContinuousLinearMap.add_apply,coord_apply,mean_apply,
    real_inner_smul_right,inner_add_right]
  ring

theorem even_mean (y : Y) (x : Positions 4 Y) : evenMode y (mean Y x) = 0 := by
  simp only [evenMode,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    coord_apply,mean_apply]
  ring

theorem odd_mean (y : Y) (u v : ℝ) (x : Positions 4 Y) : oddMode y u v (mean Y x) = 0 := by
  simp [oddMode,coord_apply,mean_apply]

variable [FiniteDimensional ℝ Y]

/-- At time π the whole phase map is known on unconstrained initial data. -/
theorem phase : (complete (Y := Y) pythagorean).atTime π = ⇑(step Y) := by
  have he (y : Y) : Signed pythagorean (evenMode y) 1 := by
    apply even_sign y 4 <;> norm_num [pythagorean]
  have ho (y : Y) : ∀ u v, Signed pythagorean (oddMode y u v) (-1) := by
    apply odd_pair (a := 1) (b := -1) (c := 1) (d := 1) (by norm_num)
    · apply odd_sign y 3 <;> norm_num [pythagorean]
    · apply odd_sign y 5 <;> norm_num [pythagorean]
  funext z
  rw [step_eq]
  refine Prod.ext (coordinates ?_ ?_ ?_) (coordinates ?_ ?_ ?_)
  · intro y
    simp only [(drift pythagorean y π z).1,map_add,map_smul,total_flip,total_mean,smul_eq_mul]
  · intro y
    simp only [(he y z).1,map_add,map_smul,even_flip,even_mean,one_mul,smul_zero,add_zero]
  · intro y u v
    simp only [(ho y u v z).1,map_add,map_smul,odd_flip,odd_mean,neg_one_mul,smul_zero,add_zero]
  · intro y
    simp only [(drift pythagorean y π z).2,total_flip]
  · intro y
    simp only [(he y z).2,even_flip,one_mul]
  · intro y u v
    simp only [(ho y u v z).2,odd_flip,neg_one_mul]

assert_kernel_only flip
assert_kernel_only mean
assert_kernel_only step
assert_kernel_only flip_apply
assert_kernel_only mean_apply
assert_kernel_only step_apply
assert_kernel_only step_eq
assert_kernel_only sites
assert_kernel_only total_flip
assert_kernel_only even_flip
assert_kernel_only odd_flip
assert_kernel_only total_mean
assert_kernel_only even_mean
assert_kernel_only odd_mean
assert_kernel_only phase

end TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square.Half
end
