import TetraStereo.Combinatorics.LeapClosedBase

/-!
# Exact plane-pair branches for the gap search

For the two normals a, b put c = a × b. The three projections of a
point m onto a, b, c determine ‖c‖² • m without division. On the line
where the first two projections are fixed, the unit sphere equation
requires the last projection squared to equal the nested radicand.
This also handles tangencies, when both branch signs give zero.
-/
namespace TetraStereo.Combinatorics.Gap
open HexagonStrip Universal.Hinge
open scoped InnerProductSpace
noncomputable section

namespace Pair

private def frame (a b c : V) (h k t : ℝ) : V :=
  h • cp b c + k • cp c a + t • c

private theorem numerator (a b c : V) (h k : ℝ) :
    h • cp b c + k • cp c a = cp c (k • a - h • b) := by
  ext i
  fin_cases i <;> simp [cp] <;> ring

private theorem cyclic (a b c : V) :
    ⟪cp b c,a⟫_ℝ = ⟪cp a b,c⟫_ℝ := by
  rw [normal_dot,normal_dot]
  unfold det
  ring

private theorem frame_iff (a b m : V) (h k t : ℝ) (d : ℝ)
    (hd : 0 < d) (eq : d = ‖cp a b‖^2) :
    d • m = frame a b (cp a b) h k t ↔
      ⟪a,m⟫_ℝ = h ∧ ⟪b,m⟫_ℝ = k ∧ ⟪cp a b,m⟫_ℝ = t := by
  constructor
  · intro line
    have proj (x : V) : d * ⟪x,m⟫_ℝ = ⟪frame a b (cp a b) h k t,x⟫_ℝ := by
      rw [← line,real_inner_smul_left,real_inner_comm x m]
    have u := proj a
    have v := proj b
    have w := proj (cp a b)
    simp only [frame,inner_add_left,real_inner_smul_left,normal_left,normal_right,
      mul_zero,add_zero,zero_add] at u v w
    rw [cyclic a b,real_inner_self_eq_norm_sq,← eq,mul_comm h] at u
    rw [cyclic b _ a,cyclic a b,real_inner_self_eq_norm_sq,← eq,mul_comm k] at v
    rw [real_inner_self_eq_norm_sq,← eq,mul_comm t] at w
    exact ⟨mul_left_cancel₀ hd.ne' u,mul_left_cancel₀ hd.ne' v,mul_left_cancel₀ hd.ne' w⟩
  rintro ⟨ha,hb,hc⟩
  have cross : k • a - h • b = cp m (cp a b) := by
    rw [triple_cp,real_inner_comm b m,real_inner_comm a m,hb,ha]
  rw [frame,numerator,cross,triple_cp,real_inner_self_eq_norm_sq,eq,hc,sub_add_cancel]

private theorem height_sq (a : Plane) {e : ℝ} (he : 0 ≤ e) :
    a.height e ^ 2 = a.offset e := by
  rw [Plane.height,mul_pow,← sq_abs (side a.positive:ℝ),side_abs,
    Real.sq_sqrt (a.offset_nonneg he),one_pow,one_mul]

/-- The fixed part in Lagrange's identity on the intersection line. -/
private theorem residual (p : Pair) {e : ℝ} (he : 0 ≤ e) (m : V)
    (hf : ⟪p.f.n.vec,m⟫_ℝ = p.f.height e) (hj : ⟪p.j.n.vec,m⟫_ℝ = p.j.height e) :
    ‖cp m (cp p.f.n.vec p.j.n.vec)‖^2 = (p.D:ℝ) - p.nested e := by
  rw [triple_cp,real_inner_comm p.j.n.vec m,real_inner_comm p.f.n.vec m,hj,hf,
    norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,height_sq _ he]
  rw [nested,E,F,Real.sqrt_mul (p.f.offset_nonneg he)]
  simp only [Int.cast_mul,Int.cast_ofNat,Axis.vec_dot,real_inner_self_eq_norm_sq,Plane.height]
  ring

private theorem sphere_iff (p : Pair) {e : ℝ} (he : 0 ≤ e) (hd : 0 < (p.D:ℝ))
    (m : V) (hf : ⟪p.f.n.vec,m⟫_ℝ = p.f.height e) (hj : ⟪p.j.n.vec,m⟫_ℝ = p.j.height e) :
    ‖m‖^2 = 1 ↔ ⟪cp p.f.n.vec p.j.n.vec,m⟫_ℝ^2 = p.nested e := by
  have eq := cp_norm m (cp p.f.n.vec p.j.n.vec)
  rw [residual p he m hf hj,real_inner_comm _ m,← p.det_eq] at eq
  constructor
  · intro hm
    rw [hm] at eq
    linarith only [eq]
  intro hs
  apply mul_right_cancel₀ hd.ne'
  linarith only [eq,hs]

private def branchValue (p : Pair) (e : ℝ) (s : Bool) :=
  (side s:ℝ) * √(p.nested e)

private theorem branch_iff (p : Pair) (e t : ℝ) :
    t^2 = p.nested e ↔ 0 ≤ p.nested e ∧ ∃ s, t = p.branchValue e s := by
  constructor
  · intro ht
    rw [← ht]
    refine ⟨sq_nonneg t,?_⟩
    rcases le_total 0 t with h|h
    · exact ⟨true,by rw [branchValue,← ht,Real.sqrt_sq h]; simp [side]⟩
    exact ⟨false,by rw [branchValue,← ht,Real.sqrt_sq_eq_abs,abs_of_nonpos h]; simp [side]⟩
  rintro ⟨hit,s,rfl⟩
  rw [branchValue,mul_pow,← sq_abs (side s:ℝ),side_abs,one_pow,one_mul,Real.sq_sqrt hit]

private def scaled (p : Pair) (e : ℝ) (s : Bool) :=
  frame p.f.n.vec p.j.n.vec (cp p.f.n.vec p.j.n.vec)
    (p.f.height e) (p.j.height e) (p.branchValue e s)

/-- Each signed test is the geometric slack multiplied by the positive determinant. -/
private theorem row_iff (p : Pair) (e : ℝ) (s : Bool) (m : V) (hd : 0 < (p.D:ℝ))
    (line : (p.D:ℝ) • m = p.scaled e s) (a : Plane) :
    a.height e ≤ ⟪a.n.vec,m⟫_ℝ ↔ 0 ≤ (p.test s a).result e := by
  rw [← mul_le_mul_iff_right₀ hd,← real_inner_smul_right,line,← sub_nonneg]
  apply iff_of_eq
  apply congrArg (fun x : ℝ => 0 ≤ x)
  have rad : (p.test s a).rad e = p.nested e := rfl
  rw [Test.result,rad]
  simp only [scaled,frame,inner_add_right,real_inner_smul_right,branchValue,Plane.height,
    Test.alpha,Test.gamma,test,Int.cast_neg,Int.cast_mul,Axis.vec_dot,w,Axis.vec_cross]
  ring

end Pair

open Pair in
theorem pair_iff (xs : List Plane) (p : Pair) {e : ℝ} (he : 0 ≤ e) (hd : 0 < p.D) :
    (∃ m, Fits xs e m ∧ ⟪p.f.n.vec,m⟫_ℝ = p.f.height e ∧ ⟪p.j.n.vec,m⟫_ℝ = p.j.height e) ↔
      0 ≤ p.nested e ∧ ∃ s, ∀ a ∈ xs, 0 ≤ (p.test s a).result e := by
  have pos : 0 < (p.D:ℝ) := by exact_mod_cast hd
  have line (m : V) (s : Bool) :
      (p.D:ℝ) • m = p.scaled e s ↔ ⟪p.f.n.vec,m⟫_ℝ = p.f.height e ∧
        ⟪p.j.n.vec,m⟫_ℝ = p.j.height e ∧ ⟪cp p.f.n.vec p.j.n.vec,m⟫_ℝ = p.branchValue e s :=
    frame_iff _ _ _ _ _ _ _ pos p.det_eq
  constructor
  · rintro ⟨m,⟨hm,pass⟩,hf,hj⟩
    obtain ⟨hit,s,hs⟩ := (branch_iff p e _).mp ((sphere_iff p he pos m hf hj).mp hm)
    have eq := (line m s).mpr ⟨hf,hj,hs⟩
    exact ⟨hit,s,fun a ha => (row_iff p e s m pos eq a).mp (pass a ha)⟩
  rintro ⟨hit,s,pass⟩
  let m := (p.D:ℝ)⁻¹ • p.scaled e s
  have eq : (p.D:ℝ) • m = p.scaled e s := smul_inv_smul₀ pos.ne' _
  obtain ⟨hf,hj,hs⟩ := (line m s).mp eq
  refine ⟨m,⟨(sphere_iff p he pos m hf hj).mpr ((branch_iff p e _).mpr ⟨hit,s,hs⟩),?_⟩,hf,hj⟩
  exact fun a ha => (row_iff p e s m pos eq a).mpr (pass a ha)

assert_kernel_only pair_iff
end
end TetraStereo.Combinatorics.Gap
