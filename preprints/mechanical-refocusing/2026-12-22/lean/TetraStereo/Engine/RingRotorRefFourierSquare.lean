import TetraStereo.Engine.RingRotorRefFourierReading

/-!
# Modes, projection and force layers on the four-cycle
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus MassCycle MassCycle.Square Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {y : Y} {p q : RingData} {r n : ℕ}

def A (y : Y) : Positions 4 Y :=
  WithLp.toLp 2 fun i => if i = 0 ∨ i = 1 then y else -y

def B (y : Y) : Positions 4 Y :=
  WithLp.toLp 2 fun i => if i = 0 ∨ i = 2 then y else -y

def obs (y : Y) : Positions 4 Y →L[ℝ] ℝ := (1/4:ℝ) • oddMode y 1 1

def P (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] : Positions 4 Y →L[ℝ] Positions 4 Y :=
  linearBonds (Exchange.J Y) Exchange.w

theorem sites (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

theorem around : (0:ZMod 4)-1 = 3 ∧ (1:ZMod 4)-1 = 0 ∧ (2:ZMod 4)-1 = 1 ∧
      (3:ZMod 4)-1 = 2 ∧ (0:ZMod 4)+1 = 1 ∧ (1:ZMod 4)+1 = 2 ∧ (2:ZMod 4)+1 = 3 ∧
      (3:ZMod 4)+1 = 0 := by decide

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem a_sites (y : Y) :
    A y 0 = y ∧ A y 1 = y ∧ A y 2 = -y ∧ A y 3 = -y := by
  simp [A,show (2:ZMod 4) ≠ 0 by decide,show (2:ZMod 4) ≠ 1 by decide,
    show (3:ZMod 4) ≠ 0 by decide,show (3:ZMod 4) ≠ 1 by decide]

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem b_sites (y : Y) :
    B y 0 = y ∧ B y 1 = -y ∧ B y 2 = y ∧ B y 3 = -y := by
  simp [B,show (1:ZMod 4) ≠ 0 by decide,show (1:ZMod 4) ≠ 2 by decide,show (3:ZMod 4) ≠ 0 by decide,
    show (3:ZMod 4) ≠ 2 by decide]

omit [FiniteDimensional ℝ Y] in
theorem obs_eq (y : Y) (x : Positions 4 Y) :
    obs y x = (⟪y,x 0⟫_ℝ - ⟪y,x 1⟫_ℝ + (⟪y,x 2⟫_ℝ - ⟪y,x 3⟫_ℝ))/4 := by
  simp [obs,oddMode,coord_apply]
  ring

omit [FiniteDimensional ℝ Y] in
theorem obs_B (hy : ‖y‖ = 1) : obs y (B y) = 1 := by
  simp only [obs_eq,b_sites,inner_neg_right,real_inner_self_eq_norm_sq,hy]
  norm_num

omit [FiniteDimensional ℝ Y] in
theorem centered (y : Y) : Half.mean Y (A y) = 0 := by
  apply PiLp.ext
  intro i
  simp only [Half.mean_apply,a_sites,PiLp.zero_apply]
  module

theorem four (y : Y) : P Y (A y) = (-16:ℝ) • A y := by
  apply PiLp.ext
  intro i
  rw [P,linearBonds_apply,assembled,Exchange.J,vertex_force]
  rcases sites i with rfl|rfl|rfl|rfl <;>
    simp only [edge_apply,scale,Real.sqrt_one,inv_one,one_smul,PiLp.smul_apply,around,a_sites,
      Exchange.w,bonds,pythagorean] <;>
    simp [show (1:ZMod 4) ≠ 0 by decide,show (1:ZMod 4) ≠ 2 by decide,show (3:ZMod 4) ≠ 0 by decide,
      show (3:ZMod 4) ≠ 2 by decide] <;> module

theorem five (y : Y) (x : Positions 4 Y) : obs y (P Y x) = -25*obs y x := by
  have a := odd_carries (p := pythagorean) y (u := 1) (v := 1) (μ := 25)
    (by norm_num [pythagorean]) (by norm_num [pythagorean]) x
  simp only [obs,P,Exchange.near_field,ContinuousLinearMap.smul_apply,smul_eq_mul,a]
  ring

def loadN (n : ℕ) (w : ZMod 4 → ℝ) (x : Positions 4 Y) (i : ZMod 4) :=
  (Multi.coeff n * w i * (‖x i - x (i+1)‖^2)^(n+1)) • (x i - x (i+1))

def forceN (n : ℕ) (w : ZMod 4 → ℝ) (x : Positions 4 Y) :=
  ∑ i, (Multi.coeff n * w i * (‖Exchange.J Y i x‖^2)^(n+1)) •
    (Exchange.J Y i).adjoint (Exchange.J Y i x)

theorem forceN_apply (n : ℕ) (w : ZMod 4 → ℝ) (x : Positions 4 Y) (i : ZMod 4) :
    forceN n w x i = loadN n w x i - loadN n w x (i-1) := by
  have h : forceN n w x = ∑ j, (Exchange.J Y j).adjoint (loadN n w x j) := by
    simp only [forceN,loadN,Exchange.J,map_smul,edge_apply,scale,Real.sqrt_one,inv_one,one_smul]
  rw [h,Exchange.J,vertex_force]
  simp only [scale,Real.sqrt_one,inv_one,one_smul]

theorem coeff0 : Multi.coeff 0 = -1/2 := by
  norm_num [Multi.coeff,Multi.seq,Multi.y,Multi.h]

theorem gc (hy : ‖y‖ = 1) (s : ℝ) :
    forceN 0 (fun _ => 1) (s • A y) = (-4*s^3) • A y := by
  have t : ‖s • y - s • -y‖^2 = 4*s^2 := by
    rw [show s • y - s • -y = (2*s) • y by module,norm_smul,hy,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  have u : ‖s • -y - s • y‖^2 = 4*s^2 := by rw [norm_sub_rev,t]
  apply PiLp.ext
  intro i
  rw [forceN_apply]
  rcases sites i with rfl|rfl|rfl|rfl <;>
    simp only [loadN,coeff0,PiLp.smul_apply,around,a_sites,t,u,sub_self,smul_zero] <;>
    module

assert_kernel_only four
assert_kernel_only five
assert_kernel_only gc
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
