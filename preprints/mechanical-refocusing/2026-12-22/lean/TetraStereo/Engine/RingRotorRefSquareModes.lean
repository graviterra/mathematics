import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCycle
import TetraStereo.Engine.RingRotorRefAssembly
import TetraStereo.Engine.RingRotorRefParameters

/-!
# Reflection coordinates of a harmonic four-cycle

With unit masses and stiffnesses (a,b,c,b), the two sums across opposite
edges decouple from the two differences. We compute this splitting for the
assembled force, testing each spatial coordinate against an arbitrary vector.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square

open scoped InnerProductSpace

structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c

def bonds (p : Weights) (i : ZMod 4) : Stretch where
  k := if i = 0 then p.a else if i = 2 then p.c else p.b
  rest := 0
  a := 1
  hk := by split_ifs <;> first | exact p.ha | exact p.hc | exact p.hb
  hr := le_rfl
  ha := one_pos

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

abbrev Site (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :=
  Positions 4 Y →L[ℝ] ℝ

def coord (y : Y) (i : ZMod 4) : Site Y :=
  (innerSL ℝ y).comp (PiLp.proj 2 (fun _ : ZMod 4 => Y) i)

theorem coord_apply (y : Y) (i : ZMod 4) (x : Positions 4 Y) :
    coord y i x = ⟪y,x i⟫_ℝ := rfl

def total (y : Y) : Site Y := coord y 0 + coord y 1 + coord y 2 + coord y 3

def evenMode (y : Y) : Site Y := coord y 0 + coord y 1 - coord y 2 - coord y 3

def oddMode (y : Y) (u v : ℝ) : Site Y :=
  u • (coord y 0 - coord y 1) + v • (coord y 2 - coord y 3)

theorem coordinates {x w : Positions 4 Y}
    (hs : ∀ y, total y x = total y w) (he : ∀ y, evenMode y x = evenMode y w)
    (hd : ∀ y u v, oddMode y u v x = oddMode y u v w) : x = w := by
  apply PiLp.ext
  intro i
  apply ext_inner_left ℝ
  intro y
  have h := hs y
  have g := he y
  have l := hd y 1 0
  have r := hd y 0 1
  simp [total,evenMode,oddMode,coord_apply] at h g l r
  have all : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases all i with rfl|rfl|rfl|rfl <;> linarith only [h,g,l,r]

variable [FiniteDimensional ℝ Y]

/-- Unit masses, with the physical displacement convention of `MassCycle`. -/
def field (p : Weights) : Positions 4 Y → Positions 4 Y :=
  Stretch.force (edge Y (scale (fun _ : ZMod 4 => 1))) (bonds p)

theorem complete (p : Weights) : Complete (field (Y := Y) p) :=
  (Stretch.split _ _).complete

theorem regular (p : Weights) : ContDiff ℝ 1 (field (Y := Y) p) :=
  (Stretch.split _ _).regular

theorem component (p : Weights) (y : Y) (i : ZMod 4) (x : Positions 4 Y) :
    coord y i (field p x) =
      -(bonds p i).k * (coord y i x - coord y (i+1) x) -
      -(bonds p (i-1)).k * (coord y (i-1) x - coord y i x) := by
  unfold field Stretch.force assembled
  rw [coord_apply,vertex_force]
  simp only [edge_apply,scale,Real.sqrt_one,inv_one,one_smul,Stretch.pull,bonds,mul_zero,
    zero_div,zero_smul,add_zero,coord_apply,inner_sub_right,real_inner_smul_right,sub_add_cancel]

private theorem around :
    (0:ZMod 4)-1 = 3 ∧ (3:ZMod 4)+1 = 0 ∧ (2:ZMod 4)-1 = 1 ∧ (3:ZMod 4)-1 = 2 ∧
    (1:ZMod 4)+1 = 2 ∧ (2:ZMod 4)+1 = 3 ∧ (1:ZMod 4) ≠ 0 ∧ (1:ZMod 4) ≠ 2 ∧
    (2:ZMod 4) ≠ 0 ∧ (3:ZMod 4) ≠ 0 ∧ (3:ZMod 4) ≠ 2 := by decide

theorem total_force (p : Weights) (y : Y) (x : Positions 4 Y) :
    total y (field p x) = 0 := by
  simp only [total,ContinuousLinearMap.add_apply,component,
    around,zero_add,sub_self]
  ring

theorem even_force (p : Weights) (y : Y) (x : Positions 4 Y) :
    evenMode y (field p x) = -(2*p.b) * evenMode y x := by
  simp only [evenMode,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,component,
    around,zero_add,sub_self]
  simp [bonds,around]
  ring

/-- The two-dimensional block of the stiffness matrix in the differences. -/
theorem odd_force (p : Weights) (y : Y) (u v : ℝ) (x : Positions 4 Y) :
    oddMode y u v (field p x) =
      -oddMode y ((2*p.a+p.b)*u + p.b*v) (p.b*u + (2*p.c+p.b)*v) x := by
  simp only [oddMode,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,component,
    around,zero_add,sub_self]
  simp [bonds,around]
  ring

assert_kernel_only coord_apply
assert_kernel_only coordinates
assert_kernel_only complete
assert_kernel_only regular
assert_kernel_only component
assert_kernel_only total_force
assert_kernel_only even_force
assert_kernel_only odd_force

end TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square
end
