import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! Exact second moments over a prime field, with no division in the moment identities. -/
namespace EmptySimplexUpper
open Finset

variable {p : ℕ} [Fact p.Prime]

def swing (x : ZMod p) : ℤ := (x.val : ℤ) - (-x).val

@[simp] theorem swing_zero : swing (0 : ZMod p) = 0 := by simp [swing]

theorem swing_val (x : ZMod p) (hx : x ≠ 0) :
    swing x = 2 * x.val - (p : ℤ) := by
  haveI : NeZero x := ⟨hx⟩
  rw [swing, ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt x
  omega

theorem swing_mean : (∑ x : ZMod p, swing x) = 0 := by
  unfold swing
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (Fintype.sum_equiv (Equiv.neg _) _ _ (by simp))

theorem scale_equiv (a : ZMod p) (ha : a ≠ 0) (f : ZMod p → ℤ) :
    (∑ x, f (a*x)) = ∑ x, f x := by
  let e : ZMod p ≃ ZMod p := Equiv.ofBijective (fun x ↦ a*x)
    (Finite.injective_iff_bijective.mp (fun _ _ h ↦ mul_left_cancel₀ ha h))
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private theorem squares (n : ℕ) (P : ℤ) :
    3 * (∑ i ∈ range n, (2 * (i : ℤ) - P)^2) =
    (n : ℤ) * (4*n^2 - 6*n + 2 - 6*P*n + 6*P + 3*P^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem swing_energy :
    3 * (∑ x : ZMod p, swing x ^ 2) = (p : ℤ)*(p-1)*(p-2) := by
  have expand (x : ZMod p) :
      swing x ^ 2 = (2 * (x.val : ℤ) - p)^2 - if x = 0 then (p : ℤ)^2 else 0 := by
    by_cases h : x = 0
    · subst x; simp
    · rw [swing_val x h, if_neg h, sub_zero]
  have convert :
      (∑ x : ZMod p, (2 * (x.val : ℤ) - p)^2) = ∑ i ∈ range p, (2 * (i : ℤ) - p)^2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (ZMod.finEquiv p).symm.toEquiv
    intro x
    change _ = (2 * (((ZMod.finEquiv p).symm x).val : ℤ) - p)^2
    congr 4
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ => rfl
  simp_rw [expand]
  rw [sum_sub_distrib, convert, sum_ite_eq', if_pos (mem_univ 0), mul_sub, squares]
  ring

assert_kernel_only swing_energy

variable {ι : Type*}

/-- The integer sawtooth contributed by a single projective direction. -/
def groupSwing (S : Finset ι) (b : ι → ZMod p) (x : ZMod p) : ℤ :=
  ∑ i ∈ S, swing (b i * x)

theorem group_mean (S : Finset ι) (b : ι → ZMod p) (hb : ∀ i ∈ S, b i ≠ 0) :
    (∑ x, groupSwing S b x) = 0 := by
  unfold groupSwing
  rw [sum_comm]
  exact sum_eq_zero fun i hi ↦ (scale_equiv (b i) (hb i hi) swing).trans swing_mean

private theorem sq_dominates (X Y P : ℤ) (lo : -P ≤ X) (hi : X ≤ P)
    (sep : Y = X ∨ Y ≤ -P ∨ P ≤ Y) : X^2 ≤ Y^2 := by
  rcases sep with h | h | h
  · rw [h]
  · nlinarith [mul_nonneg (show 0 ≤ -Y-X by omega) (show 0 ≤ -Y+X by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ Y-X by omega) (show 0 ≤ Y+X by omega)]

private theorem odd_lower (S : Finset ι) (b : ι → ZMod p)
    (hb : ∀ i ∈ S, b i ≠ 0) (hm : S.card = 1 ∨ S.card = 3) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ x, swing (u*x)^2 ≤ groupSwing S b x ^ 2 := by
  let c : ZMod p := ∑ i ∈ S, b i
  let u : ZMod p := if c = 0 then 1 else c
  have hu : u ≠ 0 := by simp [u]; split <;> simp_all
  refine ⟨u, hu, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x; simp [groupSwing]
  let L : ℤ := ∑ i ∈ S, ((b i * x).val : ℤ)
  have hL : (L : ZMod p) = c*x := by
    unfold L c
    rw [Int.cast_sum, sum_mul]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdiv : (p : ℤ) ∣ L - (c*x).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, hL, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q,hq⟩ := hdiv
  have eval : groupSwing S b x = 2 * L - (S.card : ℤ) * p := by
    unfold groupSwing L
    rw [mul_sum]
    calc
      _ = ∑ i ∈ S, (2 * ((b i * x).val : ℤ) - p) :=
        sum_congr rfl fun i hi ↦ swing_val _ (mul_ne_zero (hb i hi) hx)
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have ev : groupSwing S b x = 2 * (c*x).val + (2*q - (S.card : ℤ)) * (p : ℤ) := by
    rw [eval]
    linarith
  have h1 : (u*x).val < p := ZMod.val_lt _
  have h2 : (c*x).val < p := ZMod.val_lt _
  rw [swing_val (u*x) (mul_ne_zero hu hx), ev]
  apply sq_dominates _ _ (p : ℤ) (by omega) (by omega)
  have split : 2*q - (S.card : ℤ) = -1 ∨
      2*q - (S.card : ℤ) ≤ -3 ∨ 1 ≤ 2*q - (S.card : ℤ) := by omega
  rcases split with h | h | h
  · rw [h]
    by_cases hc : c = 0
    · right; left; simp [hc]
    · left; simp [u, hc, sub_eq_add_neg]
  · right; left
    have he := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg p)
    omega
  · right; right
    have he := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg p)
    omega

def oddWeight (m : ℕ) : ℤ := if m = 1 ∨ m = 3 then 1 else 0

/-- A class of odd size among 1,2,3 pays at least one full scalar second moment. -/
theorem group_energy (S : Finset ι) (b : ι → ZMod p) (hb : ∀ i ∈ S, b i ≠ 0) :
    oddWeight S.card * ((p : ℤ)*(p-1)*(p-2)) ≤
      3 * ∑ x, groupSwing S b x ^ 2 := by
  unfold oddWeight
  split
  next h =>
    obtain ⟨u, hu, hi⟩ := odd_lower S b hb h
    rw [one_mul, ← swing_energy, ← scale_equiv u hu (fun x ↦ swing x ^ 2)]
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ ↦ hi x)) (by decide)
  next _ =>
    rw [zero_mul]
    exact mul_nonneg (by decide) (sum_nonneg fun _ _ ↦ sq_nonneg _)

assert_kernel_only group_energy

end EmptySimplexUpper
