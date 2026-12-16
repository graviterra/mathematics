import TetraStereo.Combinatorics.LeapGermScalar
import TetraStereo.Combinatorics.HexagonNormal

/-! # Axes and signed cross products at the rational coordinates

At a Z site the first and third arms are outward. The second and fourth
are reversed so that their cross products carry the negative signs.
-/
namespace TetraStereo.Combinatorics.Universal.LeapGerm
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def lift (u : Q) : V := WithLp.toLp 2 (fun i => (u i : ℝ))

def arms : Fin 4 → Fin 8 × Fin 8 := ![(5,0),(0,6),(2,1),(1,7)]
def bond (r : Fin 8 → Q) := lift (r 1) - lift (r 0)
def ray (r : Fin 8 → Q) (j : Fin 4) :=
  cp (bond r) (lift (r (arms j).1) - lift (r (arms j).2))

theorem local_bond (a b : Q) (h : ℚ) : bond (localPose a b h) = lift a := by
  ext i
  simp [bond,localPose,lift]

theorem local_ray (a b : Q) (h : ℚ) (j : Fin 4) :
    ray (localPose a b h) j =
      if j = 1 then cp (lift a) (lift b) - (h:ℝ) • cp (lift a) (lift Z)
      else cp (lift a) (lift b) := by
  rw [ray,local_bond]
  have e0 : localPose a b h 0 = 0 := rfl
  have e1 : localPose a b h 1 = a := rfl
  have e2 : localPose a b h 2 = (3/2:ℚ) • a + b := rfl
  have e5 : localPose a b h 5 = (-1/2:ℚ) • a + b := rfl
  have e6 : localPose a b h 6 = (-1/2:ℚ) • a - b + h • Z := rfl
  have e7 : localPose a b h 7 = (3/2:ℚ) • a - b := rfl
  fin_cases j
  · erw [show arms 0 = (5,0) from rfl]
    simp only [e5,e0]
    ext m
    fin_cases m <;> norm_num [cp,lift] <;> ring
  · erw [show arms 1 = (0,6) from rfl]
    simp only [e0,e6]
    ext m
    fin_cases m <;> norm_num [cp,lift] <;> ring
  · erw [show arms 2 = (2,1) from rfl]
    simp only [e2,e1]
    ext m
    fin_cases m <;> norm_num [cp,lift] <;> ring
  · erw [show arms 3 = (1,7) from rfl]
    simp only [e1,e7]
    ext m
    fin_cases m <;> norm_num [cp,lift] <;> ring

def carrierX : V := !₂[13/15,0,0]
def carrierZ : V := !₂[0,0,1]
def tangent (p : ℝ) : V := !₂[-2*gy p/19,2*gx p/19,0]
def normal (p v : ℝ) : V := !₂[-v*gx p,-v*gy p,1]

theorem anchor_bond : bond anchor = -carrierZ := by
  rw [anchor,local_bond]
  ext j
  fin_cases j <;> norm_num [lift,Z,carrierZ,Matrix.cons_val_two]

theorem anchor_ray (j : Fin 4) : ray anchor j = carrierX := by
  rw [anchor,local_ray, Rat.cast_zero,zero_smul, sub_zero,ite_self]
  ext k
  fin_cases k <;> norm_num [cp,lift,Z,carrierX,Matrix.cons_val_two]

theorem axis_eq (p : ℚ) : lift (axis p) = tangent p := by
  ext j
  fin_cases j <;> norm_num [lift,axis,tangent,gy_cast,gx_cast,Matrix.cons_val_two]

theorem side_eq (p : ℚ) : lift (side p) = !₂[-19*gx (p:ℝ)/208,-19*gy (p:ℝ)/208,0] := by
  ext j
  fin_cases j <;> norm_num [lift,side,gy_cast,gx_cast,Matrix.cons_val_two]

private theorem first_cp (p : ℚ) : cp (lift (axis p)) (lift (side p)) = carrierZ := by
  rw [axis_eq,side_eq]
  ext j
  fin_cases j <;> norm_num [cp,carrierZ,tangent,Matrix.cons_val_two]
  linear_combination circle (p:ℝ)/104

private theorem second_cp (p v : ℚ) :
    carrierZ - ((19*v/2:ℚ):ℝ) • cp (lift (axis p)) (lift Z) = normal p v := by
  rw [axis_eq]
  ext j
  fin_cases j <;> norm_num [cp,carrierZ,tangent,normal,lift,Z,Matrix.cons_val_two] <;> ring

variable {n : ℕ}

private theorem disp (v : ℚ) (i : Fin n) (a b : Fin 8) :
    lift (pose n v (some i) a) - lift (pose n v (some i) b) =
      lift (grid n v i.val a) - lift (grid n v i.val b) := by
  ext j
  simp only [lift,PiLp.sub_apply,pose,Pi.add_apply,Pi.sub_apply]
  push_cast
  ring

theorem grid_bond (v : ℚ) (i : Fin n) :
    bond (pose n v (some i)) = tangent (param i) := by
  rw [bond,disp]
  change bond (grid n v i.val) = _
  rw [grid,local_bond,axis_eq,pq_eq]

theorem grid_ray (v : ℚ) (i : Fin n) (j : Fin 4) :
    ray (pose n v (some i)) j =
      if j = 1 then normal (param i) v else carrierZ := by
  rw [ray,bond,disp,disp]
  change ray (grid n v i.val) j = _
  rw [grid,local_ray,first_cp,second_cp,pq_eq]

assert_kernel_only anchor_ray
assert_kernel_only grid_bond
assert_kernel_only grid_ray
end
end TetraStereo.Combinatorics.Universal.LeapGerm
