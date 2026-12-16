import TetraStereo.Combinatorics.LeapRailSeed
import TetraStereo.Combinatorics.UniversalOrbitChainMeasure

/-! # A single seed and one local quartic constraint determine all normals -/
namespace TetraStereo.Combinatorics.Universal.Rail
open HexagonStrip Patch Patch.Fiber.Conic.Triple
open scoped InnerProductSpace
noncomputable section

def step (t : ℝ) := 3*t*(1+4*t)*(1+5*t)*(1-9*t)/4096

theorem seed_start : x 0 = 78 / 2^18 := by
  norm_num [x,N_zero,D_zero]

theorem seed_next (i : ℕ) : x (i+1) = step (x i) := by
  have d : (D i:ℝ) ≠ 0 := (Nat.cast_pos.mpr (D_pos i)).ne'
  rw [x,N_succ,D_succ]
  push_cast
  rw [R_eq,R_eq,R_eq]
  norm_num [c,Matrix.cons_val_two,step,x]
  field_simp
  ring

theorem x_bound (i : ℕ) : 0 ≤ x i ∧ x i < 1/3000 := by
  have d : (0:ℝ) < D i := Nat.cast_pos.mpr (D_pos i)
  have b : (3000:ℝ)*N i < D i := by exact_mod_cast seed_bound i
  exact ⟨div_nonneg (Nat.cast_nonneg _) d.le,(div_lt_iff₀ d).mpr (by linarith)⟩

private theorem square_range (i : ℕ) (j : Fin 3) :
    (57/100 : ℝ)^2 < A i j ∧ A i j < (59/100 : ℝ)^2 := by
  have h := x_bound i
  fin_cases j <;> norm_num [A,c,Matrix.cons_val_two] <;> constructor <;> linarith

theorem coord_sq (i : ℕ) (j : Fin 3) : point i j ^ 2 = A i j :=
  Real.sq_sqrt ((sq_nonneg _).trans (square_range i j).1.le)

theorem coord_bounds (i : ℕ) (j : Fin 3) :
    57/100 < point i j ∧ point i j < 59/100 := by
  have b := square_range i j
  have e := coord_sq i j
  have h : 0 ≤ point i j := Real.sqrt_nonneg _
  constructor <;> nlinarith

def normal (i : ℕ) : V := WithLp.toLp 2 (point i)

@[simp] theorem normal_coord (i : ℕ) (j : Fin 3) : normal i j = point i j := rfl

theorem unit_normal (i : ℕ) : ‖normal i‖ = 1 := by
  have h : ‖normal i‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Fin.sum_univ_succ]
    norm_num [← pow_two,coord_sq,A,c,Matrix.cons_val_two]
    ring
  nlinarith [norm_nonneg (normal i)]

theorem ray_value (m : V) (j : Fin 3) :
    ⟪m,lift (carrier j)⟫_ℝ = 20*(m 0 + m 1 + m 2) - 21*m j := by
  fin_cases j <;> norm_num [carrier,lift,PiLp.inner_apply,Fin.sum_univ_succ,
    Matrix.cons_val_two] <;> ring!

theorem normal_signed (i : ℕ) (j : Fin 3) : 0 < ⟪normal i,lift (carrier j)⟫_ℝ := by
  simp only [ray_value,normal_coord]
  linarith [coord_bounds i 0,coord_bounds i 1,coord_bounds i 2,coord_bounds i j]

theorem signed_unique (i : ℕ) (m : V)
    (sq : ∀ j, m j ^ 2 = A i j)
    (sg : ∀ j, 0 < ⟪m,lift (carrier j)⟫_ℝ) : m = normal i := by
  have dich (j : Fin 3) : m j = point i j ∨ m j = -point i j :=
    sq_eq_sq_iff_eq_or_eq_neg.mp ((sq j).trans (coord_sq i j).symm)
  have up (j : Fin 3) : m j < 59 / 100 := by
    rcases dich j with e|e <;> linarith [coord_bounds i j]
  simp only [ray_value] at sg
  ext j
  change m j = point i j
  refine (dich j).resolve_right fun e => ?_
  have lo : m j < -(57/100) := by linarith [coord_bounds i j]
  fin_cases j <;> norm_num at lo <;>
    linarith! [sg 0,sg 1,sg 2,up 0,up 1,up 2]

variable {n : ℕ}

def readX (k : Fin n) (m : V) :=
  (3 * (decode 0 0).atPoint (Chain.observed k m) - 1)/4

def Fits (m : Fin n → V) : Prop :=
  (∀ k, ‖m k‖ = 1) ∧
  (∀ k j a, 0 < ⟪m k,(Chain.probe k j).normals .E Chain.point a⟫_ℝ) ∧
  (∀ k j, (decode j j).atPoint (Chain.observed k (m k)) =
    (1+c j * readX k (m k))/3) ∧
  (∀ k, k.val = 0 → readX k (m k) = 78/2^18) ∧
  (∀ (k l : Fin n), l.val = k.val+1 → readX l (m l) = step (readX k (m k)))

theorem field_readout (k : Fin n) : readX k (normal k.val) = x k.val := by
  rw [readX,Chain.observed_eq,decode_measured,normal_coord,← pow_two,coord_sq]
  norm_num [A,c]
  ring

theorem fits_iff (m : Fin n → V) : Fits m ↔ m = fun k => normal k.val := by
  constructor
  · rintro ⟨_,sg,d,s,b⟩
    have r (a : ℕ) (ha : a < n) : readX (⟨a,ha⟩ : Fin n) (m ⟨a,ha⟩) = x a := by
      induction a with
      | zero => exact (s ⟨0,ha⟩ rfl).trans seed_start.symm
      | succ a ih =>
        have h : a < n := by omega
        rw [b ⟨a,h⟩ ⟨a+1,ha⟩ rfl, ih h,seed_next]
    funext k
    apply signed_unique
    · intro j
      have e := d k j
      rw [Chain.observed_eq,decode_measured,← pow_two] at e
      change m k j ^ 2 = (1+c j*x k.val)/3
      rw [e,show readX k (m k) = x k.val from r k.val k.isLt]
    · exact fun j => (Chain.ray_positive k j 0 (m k)).mp (sg k j 0)
  · rintro rfl
    refine ⟨fun k => unit_normal _,fun k j a =>
      (Chain.ray_positive k j a _).mpr (normal_signed _ _),?_,?_,?_⟩
    · intro k j
      rw [Chain.observed_eq,decode_measured,normal_coord,← pow_two,coord_sq,field_readout]
      rfl
    · intro k h
      rw [field_readout,h,seed_start]
    · intro k l h
      rw [field_readout,field_readout,h,seed_next]

theorem unique_field (n : ℕ) : ∃! m : Fin n → V, Fits m :=
  ⟨fun k => normal k.val, (fits_iff _).mpr rfl, fun m h => (fits_iff m).mp h⟩

assert_kernel_only fits_iff
assert_kernel_only unique_field
assert_kernel_only seed_next
end
end TetraStereo.Combinatorics.Universal.Rail
