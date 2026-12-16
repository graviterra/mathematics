import TetraStereo.Combinatorics.UniversalPatchRat
import TetraStereo.Combinatorics.UniversalPoseEraseFrame

/-! # Six spherical halfspaces for a rational pose reading

Two opposite faces encode the axial slab. Each signed carrier contributes
one face. A strictly positive margin and nonzero carriers ensure that
the closed carrier inequalities imply strict sign agreement.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip
open scoped InnerProductSpace

structure Reading where
  frame : Pose.Erase.Frame
  axial : ℚ
  margin : ℚ

def Reading.ok (x : Reading) : Bool :=
  decide (0 ≤ x.axial ∧ 0 < x.margin ∧ 0 < dot x.frame.axis x.frame.axis ∧
    ∀ i, 0 < dot (x.frame.rays i) (x.frame.rays i))

def Reading.rows (x : Reading) : List Row :=
  let a := x.frame.axis
  let D := x.axial * dot a a
  ⟨a,-1,D⟩ :: ⟨-a,-1,D⟩ :: (List.finRange 4).map fun i =>
    let r := x.frame.rays i
    ⟨r,1,x.margin * dot r r⟩

def Reading.Holds (x : Reading) (m : V) : Prop :=
  0 ≤ x.axial ∧ 0 < x.margin ∧
    Pose.Relax.Accepts x.frame.a x.frame.r m x.axial x.margin false

theorem rows_length (x : Reading) : x.rows.length = 6 := by
  simp [Reading.rows]

theorem rows_valid (x : Reading) (h : x.ok = true) : ∀ r ∈ x.rows, r.Valid := by
  rw [Reading.ok,decide_eq_true_eq] at h
  obtain ⟨hu,ht,ha,hr⟩ := h
  simp only [Reading.rows,List.forall_mem_cons,List.forall_mem_map,List.mem_finRange,
    true_implies,Row.Valid]
  have ax := mul_nonneg hu ha.le
  exact ⟨ax,ax,fun i => mul_nonneg ht.le (hr i).le⟩

private theorem positive_square (a : Q) : 0 < dot a a ↔ lift a ≠ 0 := by
  have h : 0 < (dot a a : ℝ) ↔ lift a ≠ 0 := by
    rw [lift_dot,real_inner_self_eq_norm_sq,sq_pos_iff,norm_ne_zero_iff]
  exact_mod_cast h

theorem Reading.ok_iff (x : Reading) :
    x.ok = true ↔ 0 ≤ x.axial ∧ 0 < x.margin ∧ x.frame.a ≠ 0 ∧ ∀ i, x.frame.r i ≠ 0 := by
  simp only [Reading.ok,decide_eq_true_eq,positive_square]
  rfl

private theorem slab_pass (u : ℚ) (a : Q) (m : V) (hu : 0 ≤ u) :
    ((Row.mk a (-1) (u*dot a a)).face.Pass m ∧
      (Row.mk (-a) (-1) (u*dot a a)).face.Pass m) ↔
    ⟪lift a,m⟫_ℝ^2 ≤ (u : ℝ) * ‖lift a‖^2 := by
  have neg : lift (-a) = -lift a := by ext i; simp [lift]
  have lim : 0 ≤ (u : ℝ) * ‖lift a‖^2 :=
    mul_nonneg (by exact_mod_cast hu) (sq_nonneg _)
  simp only [Row.face,Face.Pass,Rat.cast_neg,Rat.cast_one,neg_mul,one_mul,Rat.cast_mul,
    lift_dot,real_inner_self_eq_norm_sq,neg,inner_neg_left,neg_le_neg_iff]
  rw [← abs_le,Real.le_sqrt (abs_nonneg _) lim,sq_abs]

private theorem carrier_pass (t : ℚ) (r : Q) (m : V) (ht : 0 < t) (hr : lift r ≠ 0) :
    (Row.mk r 1 (t*dot r r)).face.Pass m ↔
    0 < ⟪m,lift r⟫_ℝ ∧ (t : ℝ)*‖lift r‖^2 ≤ ⟪m,lift r⟫_ℝ^2 := by
  have pos : 0 < (t : ℝ)*‖lift r‖^2 :=
    mul_pos (by exact_mod_cast ht) (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hr))
  simp only [Row.face,Face.Pass,Rat.cast_one,one_mul,Rat.cast_mul,lift_dot,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm]
  exact ⟨fun h => ⟨lt_of_lt_of_le (Real.sqrt_pos.mpr pos) h,(Real.sqrt_le_iff.mp h).2⟩,
    fun h => Real.sqrt_le_iff.mpr ⟨h.1.le,h.2⟩⟩

theorem rows_iff (x : Reading) (m : V) :
    (x.ok = true ∧ Feasible (x.rows.map Row.face) m) ↔ x.Holds m := by
  simp only [Reading.ok_iff,Feasible,Pass,List.forall_mem_map,Reading.rows,
    List.forall_mem_cons,List.mem_finRange,true_implies,Reading.Holds,Pose.Relax.Accepts,
    Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨⟨hu,ht,ha,hr⟩,hm,h1,h2,h3⟩
    exact ⟨hu,ht,ha,hm,(slab_pass _ _ m hu).mp ⟨h1,h2⟩,
      fun i => (carrier_pass _ _ m ht (hr i)).mp (h3 i)⟩
  rintro ⟨hu,ht,ha,hm,slab,car⟩
  have hr (i) : x.frame.r i ≠ 0 := by
    intro e
    have h := (car i).1
    rw [e,inner_zero_right] at h
    exact lt_irrefl _ h
  obtain ⟨h1,h2⟩ := (slab_pass _ x.frame.axis m hu).mpr slab
  exact ⟨⟨hu,ht,ha,hr⟩,hm,h1,h2,fun i =>
    (carrier_pass _ (x.frame.rays i) m ht (hr i)).mpr (car i)⟩

assert_kernel_only rows_length
assert_kernel_only rows_valid
assert_kernel_only Reading.ok_iff
assert_kernel_only rows_iff
end TetraStereo.Combinatorics.Universal.Patch
