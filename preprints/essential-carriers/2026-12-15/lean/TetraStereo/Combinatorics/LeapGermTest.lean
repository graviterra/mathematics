import TetraStereo.Combinatorics.LeapGermRays

/-! # Strict normalized carrier tests in the fixed rational frame

The scalar proof uses a vector of length 15. The site tests below use
a unit direction m with squared bounds 121/225 and 4/9.
-/
namespace TetraStereo.Combinatorics.Universal.LeapGerm
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Axial (a m : V) := a ≠ 0 ∧ ⟪a,m⟫_ℝ^2 ≤ (121/225:ℝ)*‖a‖^2
def Strict (r m : V) := 0 < ⟪m,r⟫_ℝ ∧ (4/9:ℝ)*‖r‖^2 < ⟪m,r⟫_ℝ^2
def scaled (m : V) : Point := ⟨15*m 0,15*m 1,15*m 2⟩
def direction (P : Point) : V := !₂[P.x/15,P.y/15,P.z/15]

private theorem ip (a m : V) : ⟪a,m⟫_ℝ = a 0*m 0 + a 1*m 1 + a 2*m 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ]
  ring

private theorem norm3 (a : V) : ‖a‖^2 = a 0^2 + a 1^2 + a 2^2 := by
  rw [← real_inner_self_eq_norm_sq,ip]
  ring

theorem unit_iff (m : V) : ‖m‖^2 = 1 ↔ Sphere (scaled m) := by
  rw [norm3]
  simp only [scaled,Sphere]
  constructor <;> intro h <;> linarith

theorem rescale (P : Point) : scaled (direction P) = P := by
  cases P
  simp [scaled,direction]
  constructor
  · ring
  constructor <;> ring

theorem strict_iff (r m : V) : Strict r m ↔ 10*‖r‖ < 15*⟪m,r⟫_ℝ := by
  have n := norm_nonneg r
  unfold Strict
  constructor
  · rintro ⟨p,h⟩
    nlinarith
  intro h
  exact ⟨by linarith,by nlinarith⟩

theorem x_iff (m : V) : Strict carrierX m ↔ 10 < (scaled m).x := by
  have e : ‖carrierX‖ = 13/15 := by
    have s := norm3 carrierX
    change ‖carrierX‖^2 = (13/15:ℝ)^2 + 0^2 + 0^2 at s
    nlinarith [norm_nonneg carrierX]
  rw [strict_iff,e,ip]
  norm_num [carrierX,scaled,Matrix.cons_val_two]
  constructor <;> intro h <;> linarith

theorem normZ : ‖carrierZ‖ = 1 := by
  have h := norm3 carrierZ
  change ‖carrierZ‖^2 = (0:ℝ)^2 + 0^2 + 1^2 at h
  nlinarith [norm_nonneg carrierZ]

theorem z_iff (m : V) : Strict carrierZ m ↔ 10 < (scaled m).z := by
  rw [strict_iff,normZ,ip]
  norm_num [carrierZ,scaled,Matrix.cons_val_two]

theorem anchor_iff (m : V) :
    Axial (-carrierZ) m ↔ -11 ≤ (scaled m).z ∧ (scaled m).z ≤ 11 := by
  have nz : -carrierZ ≠ 0 := by
    intro e
    have s := congrArg (fun u : V => u 2) e
    norm_num [carrierZ,Matrix.cons_val_two] at s
  rw [Axial,and_iff_right nz,ip,norm3]
  norm_num [scaled,carrierZ,Matrix.cons_val_two]
  constructor
  · intro h
    constructor <;> nlinarith
  rintro ⟨a,b⟩
  nlinarith

theorem norm_normal (p v : ℝ) : ‖normal p v‖ = radius v := by
  have h : ‖normal p v‖^2 = 1+104*v^2 := by
    rw [norm3]
    norm_num [normal,Matrix.cons_val_two]
    linear_combination v^2 * circle p
  rw [radius,← h,Real.sqrt_sq (norm_nonneg _)]

theorem tilt_iff {n : ℕ} (v : ℝ) (i : Fin n) (m : V) :
    Strict (normal (param i) v) m ↔ Tilt v (scaled m) i := by
  rw [strict_iff,norm_normal,ip]
  simp [Tilt,scaled,normal,proj]
  constructor <;> intro h <;> linarith

theorem norm_tangent (p : ℝ) : ‖tangent p‖^2 = 4*104/361 := by
  rw [norm3]
  norm_num [tangent,Matrix.cons_val_two]
  linear_combination (4/361) * circle p

theorem tangent_safe (p : ℝ) (m : V) (h : Safe (scaled m)) : Axial (tangent p) m := by
  have nz : tangent p ≠ 0 := by
    intro e
    have := norm_tangent p
    rw [e,norm_zero] at this
    norm_num at this
  refine ⟨nz,?_⟩
  have b := slab_bound p h.2.1
  rw [norm_tangent,ip]
  simp [scaled,tangent] at b ⊢
  linarith

assert_kernel_only rescale
assert_kernel_only unit_iff
assert_kernel_only x_iff
assert_kernel_only z_iff
assert_kernel_only anchor_iff
assert_kernel_only tilt_iff
assert_kernel_only tangent_safe
end
end TetraStereo.Combinatorics.Universal.LeapGerm
