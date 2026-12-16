import TetraStereo.Combinatorics.UniversalPoseGridDefs

/-! # Closed carrier and axial tests with the same fixed rational bound

All input axes and rays are supplied before normalization. Scale the
unknown normal by three so the anchor forces x ≥ 2 and |z| ≤ 2.
-/
namespace TetraStereo.Combinatorics.Universal.Pose.Grid
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def tilt (n : ℕ) := (5*w n^2-4)/(4*w n)

theorem tilt_spec (n : ℕ) (hn : 2 ≤ n) :
    0 < tilt n ∧ tilt n ≤ 1/4 ∧ 15/16 ≤ w n ∧ w n ≤ 1 ∧
    (5*w n - 2*tilt n)^2 = 4*(5+tilt n^2) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have k : 0 < 2*(n:ℝ) := by linarith
  have d : D n ≤ 1/4 := by rw [D,div_le_iff₀ k]; linarith
  have e : 0 < D n := div_pos one_pos k
  have a : 15/16 ≤ w n := by unfold w; nlinarith
  have b : w n ≤ 1 := sub_le_self _ (sq_nonneg _)
  have c : 0 < 4*w n := by linarith
  have f : tilt n * (4*w n) = 5*w n^2-4 := div_mul_cancel₀ _ c.ne'
  refine ⟨div_pos ?_ c, (div_le_iff₀ c).mpr ?_,a,b,?_⟩
  · nlinarith
  · nlinarith
  linarith only [f]

def baseAxis : V := !₂[0,0,-1]
def baseRay : V := !₂[1,0,0]
def axis (p v : ℝ) : V := !₂[X p,Y p,-v]
def ray (p v : ℝ) : V := !₂[v*X p,v*Y p,5]
def vec (x y z : ℝ) : V := !₂[x/3,y/3,z/3]

def test (a r m : V) := Relax.Accepts a (fun _ => r) m (4/9) (4/9) false

theorem test_iff (a r m : V) :
    test a r m ↔ a ≠ 0 ∧ ‖m‖^2 = 1 ∧ (3*⟪a,m⟫_ℝ)^2 ≤ 4*‖a‖^2 ∧
      0 < 3*⟪m,r⟫_ℝ ∧ 4*‖r‖^2 ≤ (3*⟪m,r⟫_ℝ)^2 := by
  simp only [test,Relax.Accepts,Bool.false_eq_true,if_false,forall_const]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  all_goals constructor <;> intro h <;> linarith only [h]

theorem normSq (a : V) : ‖a‖^2 = a 0*a 0 + a 1*a 1 + a 2*a 2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

theorem vec_sq (x y z : ℝ) : ‖vec x y z‖^2 = 1 ↔ x^2+y^2+z^2 = 9 := by
  rw [normSq]
  norm_num [vec,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
  constructor <;> intro h <;> linarith only [h]

theorem anchor (x y z : ℝ) :
    test baseAxis baseRay (vec x y z) ↔ x^2+y^2+z^2 = 9 ∧ 2 ≤ x ∧ |z| ≤ 2 := by
  have nz : baseAxis ≠ 0 := by
    intro h
    have g := congrArg (fun a : V => a 2) h
    norm_num [baseAxis,Matrix.cons_val_two] at g
  rw [test_iff,vec_sq,and_iff_right nz,normSq,normSq]
  norm_num [baseAxis,baseRay,vec,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two,abs_le]
  intro _
  constructor
  · rintro ⟨b,c,d⟩
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  rintro ⟨b,c,d⟩
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem row (p v x y z : ℝ) (h : X p^2+Y p^2 = 5) :
    let k := X p*x + Y p*y
    test (axis p v) (ray p v) (vec x y z) ↔ x^2+y^2+z^2 = 9 ∧
      (k-v*z)^2 ≤ 4*(5+v^2) ∧ 0 < v*k+5*z ∧ 4*(5*v^2+25) ≤ (v*k+5*z)^2 := by
  have a : ‖axis p v‖^2 = 5+v^2 := by
    rw [normSq]
    norm_num [axis,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
    linarith only [h]
  have nz : axis p v ≠ 0 := by
    intro e
    rw [e,norm_zero] at a
    nlinarith
  have b : ‖ray p v‖^2 = 5*v^2+25 := by
    rw [normSq]
    norm_num [ray,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
    linarith only [congrArg (fun q : ℝ => v^2*q) h]
  have c : 3*⟪axis p v,vec x y z⟫_ℝ = X p*x + Y p*y - v*z := by
    norm_num [axis,vec,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
    ring
  have d : 3*⟪vec x y z,ray p v⟫_ℝ = v*(X p*x+Y p*y)+5*z := by
    norm_num [ray,vec,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
    ring
  rw [test_iff,vec_sq,and_iff_right nz,a,b,c,d]

theorem orthogonal (p v : ℝ) (h : X p^2+Y p^2 = 5) : ⟪axis p v,ray p v⟫_ℝ = 0 := by
  norm_num [axis,ray,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
  linarith only [congrArg (fun q : ℝ => v*q) h]

assert_kernel_only tilt_spec
assert_kernel_only anchor
assert_kernel_only row
assert_kernel_only orthogonal
end
end TetraStereo.Combinatorics.Universal.Pose.Grid
