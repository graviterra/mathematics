import TetraStereo.Combinatorics.UniversalFiberGeoBasic

/-! # Exact points over a real parameter

Only the radicands move. The directions and the coefficient of
the mixed square root are those of the rational job at zero.
A nonnegative outer radicand, including a double root at zero,
is required before using either candidate.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber
open HexagonStrip Germ
open scoped InnerProductSpace
noncomputable section

def offset (j : Job) (t : ℝ) : ℝ :=
  let z := center j
  (1 - dot z.u z.u * rad j.1.1 t - dot z.v z.v * rad j.1.2 t) / (denom j : ℝ)

def delta (j : Job) (t : ℝ) : ℝ :=
  offset j t + (center j).F * Real.sqrt (rad j.1.1 t * rad j.1.2 t)

def point (j : Job) (t : ℝ) : V :=
  Real.sqrt (rad j.1.1 t) • lift (center j).u +
    Real.sqrt (rad j.1.2 t) • lift (center j).v +
    Real.sqrt (delta j t) • lift (center j).w

theorem denom_pos (j : Job) :
    0 < denom j ↔ cp (lift j.1.1.a) (lift j.1.2.a) ≠ 0 := by
  rw [denom,← Rat.cast_pos (K := ℝ),lift_dot,lift_cross,real_inner_self_eq_norm_sq,
    sq_pos_iff,norm_ne_zero_iff]

private def foot (p : Moving × Moving) (t : ℝ) : V :=
  let c := cp (lift p.1.a) (lift p.2.a)
  (‖c‖^2)⁻¹ • ((face t p.1).h • cp (lift p.2.a) c + (face t p.2).h • cp c (lift p.1.a))

private theorem foot_coeff (j : Job) (t : ℝ) :
    Real.sqrt (rad j.1.1 t) • lift (center j).u +
      Real.sqrt (rad j.1.2 t) • lift (center j).v = foot j.1 t := by
  simp only [foot,center,trial,sample,Moving.get,coeff,face,lift_smul,lift_dot,lift_cross,
    Rat.cast_div,real_inner_self_eq_norm_sq,smul_add,smul_smul]
  congr 2 <;> ring

private theorem square (u v w : Q) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (1-(dot u u : ℝ)*A-(dot v v : ℝ)*B)/(dot w w : ℝ) +
      ((-2*dot u v/dot w w : ℚ) : ℝ) * Real.sqrt (A*B) =
    (1 - ‖Real.sqrt A • lift u + Real.sqrt B • lift v‖^2) / ‖lift w‖^2 := by
  push_cast
  rw [lift_dot,lift_dot,lift_dot,lift_dot,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,Real.sqrt_mul ha,
    norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    Real.sq_sqrt ha,Real.sq_sqrt hb]
  ring

private theorem delta_coeff (j : Job) (t : ℝ) (a : 0 ≤ rad j.1.1 t) (b : 0 ≤ rad j.1.2 t) :
    delta j t = (1-‖foot j.1 t‖^2) / ‖cp (lift j.1.1.a) (lift j.1.2.a)‖^2 := by
  rw [← foot_coeff j,← lift_cross]
  exact square (center j).u (center j).v (cross j.1.1.a j.1.2.a) _ _ a b

private theorem point_coeff (j : Job) (t : ℝ) :
    point j t = foot j.1 t +
      (Real.sqrt (delta j t) * (j.2 : ℝ)) • cp (lift j.1.1.a) (lift j.1.2.a) := by
  rw [point,foot_coeff]
  change _ + _ • lift (j.2 • cross j.1.1.a j.1.2.a) = _
  rw [lift_smul,lift_cross,smul_smul]

private theorem norm_coeff (j : Job) (t : ℝ) :
    ‖point j t‖^2 = ‖foot j.1 t‖^2 +
      (Real.sqrt (delta j t) * (j.2 : ℝ))^2 * ‖cp (lift j.1.1.a) (lift j.1.2.a)‖^2 := by
  have orth : ⟪foot j.1 t, cp (lift j.1.1.a) (lift j.1.2.a)⟫_ℝ = 0 := by
    unfold foot
    rw [real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      Hinge.normal_right,Hinge.normal_left]
    ring
  rw [point_coeff,norm_add_sq_real,real_inner_smul_right,orth,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_zero,mul_zero,add_zero]

theorem root_exists (p : Moving × Moving) (t : ℝ) (a : 0 ≤ rad p.1 t) (b : 0 ≤ rad p.2 t)
    (m : V) (hm : ‖m‖^2 = 1) (bind : Binds t p m) :
    ∃ s ∈ ([1,-1] : List ℚ), 0 ≤ delta (p,s) t ∧ point (p,s) t = m := by
  obtain ⟨ne,e,f⟩ := bind
  have hit := hits_mem _ _ _ _ _ ne hm e f
  let c := cp (lift p.1.a) (lift p.2.a)
  let d := (1-‖foot p t‖^2)/‖c‖^2
  change m ∈ [foot p t + Real.sqrt d • c, foot p t - Real.sqrt d • c] at hit
  have candidate : ∃ s ∈ ([1,-1] : List ℚ), point (p,s) t = m := by
    rcases List.mem_cons.mp hit with pos | neg
    · refine ⟨1, by simp, ?_⟩
      rw [point_coeff,delta_coeff (p,1) t a b,Rat.cast_one,mul_one]
      exact pos.symm
    refine ⟨-1, by simp, ?_⟩
    rw [point_coeff,delta_coeff (p,-1) t a b,Rat.cast_neg,Rat.cast_one,mul_neg_one,
      neg_smul,← sub_eq_add_neg]
    exact (List.mem_singleton.mp neg).symm
  obtain ⟨s,hs,eq⟩ := candidate
  refine ⟨s,hs,?_,eq⟩
  rw [delta_coeff (p,s) t a b]
  rw [← eq,norm_coeff] at hm
  apply div_nonneg _ (sq_nonneg _)
  rw [← hm,add_sub_cancel_left]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem root_unit (j : Job) (t : ℝ) (a : 0 ≤ rad j.1.1 t) (b : 0 ≤ rad j.1.2 t)
    (n : 0 < denom j) (hs : j.2 ∈ ([1,-1] : List ℚ)) (good : 0 ≤ delta j t) :
    ‖point j t‖^2 = 1 := by
  have sg : (j.2 : ℝ)^2 = 1 := by
    rw [List.mem_cons,List.mem_singleton] at hs
    rcases hs with h | h <;> norm_num [h]
  have ne := (denom_pos j).mp n
  rw [norm_coeff,mul_pow,sg,mul_one,Real.sq_sqrt good,delta_coeff j t a b,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)),add_sub_cancel]

assert_kernel_only denom_pos
assert_kernel_only root_exists
assert_kernel_only root_unit
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber
