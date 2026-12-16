import TetraStereo.Combinatorics.UniversalFiberProject
import TetraStereo.Combinatorics.UniversalPatchReading

/-! # One shared normal with an arbitrary vector of coupled affine limits

Every signed projection must be positive. All other constraints reduce
to homogeneous quadratics, regardless of the number of scalar inputs.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.FM
open HexagonStrip
open scoped InnerProductSpace

structure Dial (n : ℕ) where
  base : ℚ
  slope : Fin n → ℚ

structure Sensor (n : ℕ) where
  frame : Pose.Erase.Frame
  axial : Dial n
  margin : Dial n
  strict : Bool

variable {n : ℕ}

noncomputable def Dial.atPoint (d : Dial n) (t : Fin n → ℝ) :=
  d.base + ∑ i, (d.slope i : ℝ) * t i

def bound (a : Q) (d : Dial n) (k : ℚ) (s : Bool) : Cut n :=
  let c := k * dot a a
  ⟨.add (.scale (c*d.base) .norm) (.scale (-k) (.sq a)),fun i => c*d.slope i,s⟩

theorem bound_value (a : Q) (d : Dial n) (k : ℚ) (s : Bool) (m : V) (unit : ‖m‖^2 = 1)
    (t : Fin n → ℝ) : (bound a d k s).value m t =
      k * (d.atPoint t * ‖lift a‖^2 - ⟪lift a,m⟫_ℝ^2) := by
  simp only [Cut.value,bound,Form.val,unit,Dial.atPoint,Rat.cast_neg,Rat.cast_mul,
    lift_dot,real_inner_self_eq_norm_sq,mul_assoc,← Finset.mul_sum]
  ring

def Sensor.cuts (x : Sensor n) : List (Cut n) :=
  bound x.frame.axis x.axial 1 false :: (List.finRange 4).map fun i =>
    bound (x.frame.rays i) x.margin (-1) x.strict

def Sensor.signs (x : Sensor n) (m : V) :=
  x.frame.a ≠ 0 ∧ ∀ i, 0 < ⟪m,x.frame.r i⟫_ℝ

def Sensor.read (x : Sensor n) (m : V) (t : Fin n → ℝ) :=
  Pose.Relax.Accepts x.frame.a x.frame.r m (x.axial.atPoint t) (x.margin.atPoint t) x.strict

theorem Sensor.iff (x : Sensor n) (m : V) (unit : ‖m‖^2 = 1) (t : Fin n → ℝ) :
    x.read m t ↔ x.signs m ∧ Fits x.cuts m t := by
  have ax : Rel false 0 ((bound x.frame.axis x.axial 1 false).value m t) ↔
      ⟪x.frame.a,m⟫_ℝ^2 ≤ x.axial.atPoint t * ‖x.frame.a‖^2 := by
    rw [bound_value _ _ _ _ _ unit]
    simp only [Rel,Bool.false_eq_true,if_false,Rat.cast_one,one_mul,sub_nonneg]
    rfl
  have ray (i) : Rel x.strict 0 ((bound (x.frame.rays i) x.margin (-1) x.strict).value m t) ↔
      (if x.strict then x.margin.atPoint t * ‖x.frame.r i‖^2 < ⟪m,x.frame.r i⟫_ℝ^2
       else x.margin.atPoint t * ‖x.frame.r i‖^2 ≤ ⟪m,x.frame.r i⟫_ℝ^2) := by
    rw [bound_value _ _ _ _ _ unit,real_inner_comm]
    change Rel x.strict 0 (((-1 : ℚ):ℝ) *
      (x.margin.atPoint t * ‖x.frame.r i‖^2 - ⟪m,x.frame.r i⟫_ℝ^2)) ↔ _
    simp only [Rel,Rat.cast_neg,Rat.cast_one,neg_one_mul,neg_sub,sub_pos,sub_nonneg]
  simp only [read,signs,Pose.Relax.Accepts,unit,true_and,Fits,cuts,List.forall_mem_cons,
    List.forall_mem_map,List.mem_finRange,true_implies]
  exact ⟨fun h => ⟨⟨h.1,fun i => (h.2.2 i).1⟩,ax.mpr h.2.1,fun i => (ray i).mpr (h.2.2 i).2⟩,
    fun h => ⟨h.1.1,ax.mp h.2.1,fun i => ⟨h.1.2 i,(ray i).mp (h.2.2 i)⟩⟩⟩

/-- Other includes arbitrary affine coupling constraints (multiples of
the norm form) and can even contain additional quadratic sensors. -/
theorem sensors (xs : List (Sensor n)) (other : List (Cut n)) (m : V) (unit : ‖m‖^2 = 1) :
    (∃ t, (∀ x ∈ xs, x.read m t) ∧ Fits other m t) ↔
      (∀ x ∈ xs, x.signs m) ∧ Region (xs.flatMap Sensor.cuts ++ other) m := by
  simp only [exact_iff,Fits,List.forall_mem_append,List.forall_mem_flatMap,Sensor.iff _ _ unit]
  exact ⟨fun ⟨t,h,g⟩ => ⟨fun x hx => (h x hx).1,t,fun x hx => (h x hx).2,g⟩,
    fun ⟨a,t,h,g⟩ => ⟨t,fun x hx => ⟨a x hx,h x hx⟩,g⟩⟩

assert_kernel_only bound_value
assert_kernel_only Sensor.iff
assert_kernel_only sensors
end TetraStereo.Combinatorics.Universal.Patch.Fiber.FM
