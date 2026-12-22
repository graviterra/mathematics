import TetraStereo.KernelOnly
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Sharp segment estimates for finite moment transport -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

def beta (a b : ℝ) (j k : ℕ) := ∫ x in a..b, (x-a)^j * (b-x)^k

theorem beta_step (a b : ℝ) (j k : ℕ) :
    (j+1:ℝ) * beta a b j (k+1) = (k+1:ℝ) * beta a b (j+1) k := by
  have der (x : ℝ) :
      HasDerivAt (fun y : ℝ => (y-a)^(j+1) * (b-y)^(k+1))
        ((j+1:ℝ) * ((x-a)^j * (b-x)^(k+1)) -
          (k+1:ℝ) * ((x-a)^(j+1) * (b-x)^k)) x := by
    convert (((hasDerivAt_id' x).sub_const a).pow (j+1)).mul
      (((hasDerivAt_id' x).const_sub b).pow (k+1)) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply]
    ring
  have eq := integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => der x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at eq
  simp only [sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero,zero_mul] at eq
  exact sub_eq_zero.mp eq

theorem beta_exact (a b : ℝ) (j k : ℕ) :
    ((j+k+1 : ℕ) : ℝ) * (Nat.choose (j+k) j : ℝ) * beta a b j k = (b-a)^(j+k+1) := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.add_zero,Nat.choose_self,Nat.cast_one,mul_one,beta,pow_zero]
    rw [integral_comp_sub_right (fun x : ℝ => x^j) a,integral_pow,sub_self,
      zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_one]
    field_simp
  | succ k ih =>
    have hc : (Nat.choose (j+(k+1)) (j+1) : ℝ) * (j+1:ℝ) =
        Nat.choose (j+(k+1)) j * (k+1:ℝ) := by
      exact_mod_cast (show Nat.choose (j+(k+1)) (j+1) * (j+1) =
          Nat.choose (j+(k+1)) j * (k+1) by
        rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel_left])
    have e := ih (j+1)
    rw [show j+1+k = j+(k+1) by omega] at e
    rw [← e]
    apply mul_right_cancel₀ (show (j+1 : ℝ) ≠ 0 by positivity)
    linear_combination
      ((j+(k+1)+1 : ℕ) : ℝ) * (Nat.choose (j+(k+1)) j : ℝ) * beta_step a b j k -
      ((j+(k+1)+1 : ℕ) : ℝ) * beta a b (j+1) k * hc

def poly : List ℝ → ℝ → ℝ
  | [], _ => 1
  | c :: t, x => (x-c) * poly t x

theorem cont_poly (t : List ℝ) : Continuous (poly t) := by
  induction t with
  | nil => exact continuous_const
  | cons c t ih => exact (continuous_id.sub continuous_const).mul ih

/-- The sign of the polynomial and the distances of all its roots are
encoded together by a pointwise lower bound on every oriented segment. -/
def Floor (t : List ℝ) (σ a b : ℝ) : Prop :=
  ∃ j k : ℕ, j+k = t.length ∧ ∀ x ∈ Set.Icc a b,
    (x-a)^j * (b-x)^k ≤ σ * poly t x

def middle (d : ℕ) : ℝ := Nat.choose d (d/2)

theorem floor_bound {a b σ : ℝ} {t : List ℝ} (hab : a ≤ b) (hf : Floor t σ a b) :
    (b-a)^(t.length+1) ≤ ((t.length+1:ℕ):ℝ) * middle t.length *
      (σ * ∫ x in a..b, poly t x) := by
  obtain ⟨j,k,eq,h⟩ := hf
  have hβ : 0 ≤ beta a b j k := integral_nonneg hab fun x hx =>
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.1) _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  have hl : beta a b j k ≤ σ * ∫ x in a..b, poly t x := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((continuous_const.mul (cont_poly t)).intervalIntegrable _ _) h
  rw [← eq,← beta_exact a b j k]
  unfold middle
  gcongr
  exact Nat.choose_le_middle _ _

assert_kernel_only floor_bound
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
