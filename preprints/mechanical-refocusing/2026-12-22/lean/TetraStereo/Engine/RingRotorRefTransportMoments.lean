import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportMatch

/-! # Binomial majorants for integrals over a transport plan -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

def flux (l : List Move) (f : ℝ → ℝ) := tally l fun p => ∫ x in p.a..p.b, f x

def envelope (R : ℝ) (d : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (d+1), (d.choose j : ℝ) * R^(d-j) * f j

theorem pascal (R : ℝ) (d : ℕ) (f : ℕ → ℝ) :
    envelope R (d+1) f = envelope R d (fun j => f (j+1)) + R * envelope R d f := by
  unfold envelope
  rw [Finset.sum_range_succ',Finset.sum_range_succ (f := fun j =>
    (d.choose j : ℝ) * R^(d-j) * f (j+1)),Finset.sum_range_succ' (f := fun j =>
    (d.choose j : ℝ) * R^(d-j) * f j),mul_add,Finset.mul_sum]
  rw [Finset.sum_range_succ (f := fun j => ((d+1).choose (j+1) : ℝ) *
    R^(d+1-(j+1)) * f (j+1))]
  have e : ∑ j ∈ Finset.range d, ((d+1).choose (j+1) : ℝ) * R^(d+1-(j+1)) * f (j+1) =
      (∑ j ∈ Finset.range d, (d.choose j : ℝ) * R^(d-j) * f (j+1)) +
      ∑ j ∈ Finset.range d, R * ((d.choose (j+1) : ℝ) * R^(d-(j+1)) * f (j+1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [Nat.choose_succ_succ',Nat.cast_add,Nat.add_sub_add_right,
      show d-j = d-(j+1)+1 by omega,pow_succ]
    ring
  rw [e]
  simp only [Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,Nat.sub_self,Nat.sub_zero,pow_succ]
  ring

theorem flux_step (l : List Move) (t : List ℝ) (c : ℝ) (i : ℕ) :
    flux l (fun x => poly (c::t) x * x^i) =
      flux l (fun x => poly t x * x^(i+1)) - c * flux l (fun x => poly t x * x^i) := by
  induction l with
  | nil => simp [flux,tally]
  | cons p l ih =>
    have eq : (fun x => poly (c::t) x * x^i) =
        (fun x => poly t x * x^(i+1) - c * (poly t x * x^i)) := by
      funext x
      rw [poly]
      ring
    simp only [flux,tally_cons] at ih ⊢
    rw [ih,eq,intervalIntegral.integral_sub (f := fun x => poly t x * x^(i+1))
      (g := fun x => c * (poly t x * x^i))
      (((cont_poly t).mul (continuous_id.pow _)).intervalIntegrable _ _)
      ((continuous_const.mul ((cont_poly t).mul (continuous_id.pow _))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    ring

theorem flux_bound (l : List Move) (R : ℝ) (hR : 0 ≤ R) (t : List ℝ)
    (ht : ∀ c ∈ t, |c| ≤ R) (i : ℕ) :
    |flux l (fun x => poly t x * x^i)| ≤
      envelope R t.length (fun j => |flux l (fun x => x^(i+j))|) := by
  induction t generalizing i with
  | nil => simp [poly,envelope]
  | cons c t ih =>
    have hb : ∀ b ∈ t, |b| ≤ R := fun b hb => ht b (by simp [hb])
    rw [List.length_cons,pascal,flux_step]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa only [show ∀ j, i+1+j = i+(j+1) from fun j => by omega] using ih hb (i+1)
    · rw [abs_mul]
      exact mul_le_mul (ht _ (by simp)) (ih hb i) (abs_nonneg _) hR

variable {R : ℝ} {μ ν : Atoms R} {l : List Move}

def gap (μ ν : Atoms R) (i : ℕ) := ν.val (fun x => x^i) - μ.val (fun x => x^i)

theorem integral_tally (l : List Move) (j : ℕ) :
    (j+1:ℝ) * flux l (fun x => x^j) =
    tally l (fun p => p.b^(j+1)) - tally l (fun p => p.a^(j+1)) := by
  induction l with
  | nil => simp [flux,tally]
  | cons p l ih =>
    simp only [flux,tally_cons] at ih ⊢
    rw [mul_add,ih,integral_pow]
    field_simp
    ring

def error (μ ν : Atoms R) (d : ℕ) :=
  ∑ j ∈ Finset.range (d+1), ((d+1).choose (j+1) : ℝ) * R^(d-j) * |gap μ ν (j+1)|

theorem Match.moments (h : Match μ ν l) (t : List ℝ) (hR : 0 ≤ R)
    (ht : ∀ c ∈ t, |c| ≤ R) :
    ((t.length+1 : ℕ) : ℝ) * |flux l (poly t)| ≤ error μ ν t.length := by
  have hb := flux_bound l R hR t ht 0
  simp only [pow_zero,mul_one,Nat.zero_add] at hb
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
  unfold envelope error
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  have hg : gap μ ν (j+1) = (j+1:ℝ) * flux l (fun x => x^j) := by
    rw [integral_tally, gap, ← h.dst, ← h.src]
  have hc : ((t.length+1:ℕ):ℝ) * (t.length.choose j : ℝ) =
      ((t.length+1).choose (j+1) : ℝ) * (j+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq t.length j
  rw [hg,abs_mul,abs_of_pos (show (0:ℝ) < j+1 by positivity)]
  linear_combination R^(t.length-j) * |flux l (fun x => x^j)| * hc

assert_kernel_only Match.moments
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
