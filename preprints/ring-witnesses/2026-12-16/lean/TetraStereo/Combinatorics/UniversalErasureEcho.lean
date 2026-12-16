import TetraStereo.Combinatorics.UniversalInternalSpacing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Three pooled readings identify a surviving prime clock

We start at the deterministic mean-variance identity (1) of the supplied
note, with an arbitrary set of retained primes. No asymptotic number
theory is needed. The readings are absolute values of the pooled excess
statistic at one memory setting, with independently chosen window lengths.
-/
namespace TetraStereo.Combinatorics.Universal.Erasure.Echo
open Real Set
open scoped Classical
noncomputable section

def knot (p k : ℕ) := Real.log ((p^k : ℕ) : ℝ)

def hinge (r : ℝ) (i : ℕ × ℕ) (L : ℝ) :=
  r ^ (i.2-1) / Real.log i.1 * max (L - knot i.1 i.2) 0

def Valid (S : Set ℕ) (i : ℕ × ℕ) := i.1.Prime ∧ i.1 ∈ S ∧ 0 < i.2

/-- All active return labels up to a window, including zero-contribution ties. -/
def labels (S : Set ℕ) (B : ℝ) :=
  let q := Finset.range (⌊Real.exp B⌋₊+1)
  (q ×ˢ q).filter (fun i => Valid S i ∧ knot i.1 i.2 ≤ B)

def signal (S : Set ℕ) (r L : ℝ) := ∑ i ∈ labels S L, hinge r i L

def width (p k : ℕ) := 1 / ((p^k : ℕ) + (1:ℝ))

def second (f : ℝ → ℝ) (x h : ℝ) := f (x+h) - 2 * f x + f (x-h)

variable {S : Set ℕ} {p k : ℕ} {r x B : ℝ}

theorem hinge_eq (i : ℕ × ℕ) (hp : i.1.Prime) (L r : ℝ) :
    hinge r i L = r ^ (i.2-1) * max (L / Real.log i.1 - i.2) 0 := by
  have a : 0 < Real.log i.1 := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [hinge,knot,Nat.cast_pow,Real.log_pow,div_mul_eq_mul_div,
    mul_div_assoc]
  congr 1
  rw [div_eq_mul_inv,mul_comm, mul_max_of_nonneg _ _ (inv_nonneg.mpr a.le),mul_zero]
  congr 1
  rw [mul_sub,mul_left_comm _ (i.2 : ℝ),inv_mul_cancel₀ a.ne',mul_one,mul_comm,div_eq_mul_inv]

theorem mem_labels (i : ℕ × ℕ) : i ∈ labels S B ↔ Valid S i ∧ knot i.1 i.2 ≤ B := by
  rw [labels,Finset.mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  have a := h.1.1
  have b : i.1 ^ i.2 ≤ ⌊Real.exp B⌋₊ := by
    apply Nat.le_floor
    exact (Real.log_le_iff_le_exp (by exact_mod_cast pow_pos a.pos i.2 :
      0 < ((i.1^i.2 : ℕ) : ℝ))).mp h.2
  have c : i.1 ≤ i.1 ^ i.2 := Nat.le_self_pow (by exact h.1.2.2.ne') _
  have d := (Nat.lt_two_pow_self (n := i.2)).le.trans
    (Nat.pow_le_pow_left a.two_le i.2)
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (c.trans b)),
    Finset.mem_range.mpr (Nat.lt_succ_of_le (d.trans b))⟩

theorem extend (S : Set ℕ) (r : ℝ) (e : x ≤ B) :
    signal S r x = ∑ i ∈ labels S B, hinge r i x := by
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨a,b⟩ := (mem_labels i).mp hi
    exact (mem_labels i).mpr ⟨a,b.trans e⟩
  intro i hi lo
  have a := ((mem_labels i).mp hi).1
  have lt : x < knot i.1 i.2 := lt_of_not_ge fun h => lo ((mem_labels i).mpr ⟨a,h⟩)
  rw [hinge,max_eq_right (by linarith),mul_zero]

theorem unique_power (hp : p.Prime) (hk : 0 < k) (i : ℕ × ℕ)
    (v : Valid S i) (e : p^k = i.1^i.2) : i = (p,k) := by
  have a : p = i.1 := Nat.prime_eq_prime_of_dvd_pow hp v.1
    (e ▸ dvd_pow_self p hk.ne')
  rw [← a] at e
  exact Prod.ext a.symm ((pow_right_strictMono₀ hp.one_lt).injective e).symm

theorem isolated (hp : p.Prime) (hk : 0 < k) (i : ℕ × ℕ) (v : Valid S i)
    (h : i ≠ (p,k)) (r : ℝ) :
    second (hinge r i) (knot p k) (width p k) = 0 := by
  have a : width p k ≤ |knot p k - knot i.1 i.2| :=
    Price.Internal.nat_log_spacing _ _ (pow_pos hp.pos _) (pow_pos v.1.pos _)
      (mt (unique_power hp hk i v) h)
  have pos : 0 < width p k := by unfold width; positivity
  unfold second hinge
  rcases le_abs.mp a with a|a
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem detect (hp : p.Prime) (hk : 0 < k) (S : Set ℕ) (r : ℝ) :
    second (signal S r) (knot p k) (width p k) =
      if p ∈ S then r^(k-1) / Real.log p * width p k else 0 := by
  have a : 0 < width p k := by unfold width; positivity
  let x := knot p k
  let h := width p k
  have all : second (signal S r) x h =
      ∑ i ∈ labels S (x+h), second (hinge r i) x h := by
    unfold second
    rw [extend S r (show x ≤ x+h by unfold h; linarith),
      extend S r (show x-h ≤ x+h by unfold h; linarith),signal,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [all]
  by_cases present : p ∈ S
  · have mem : (p,k) ∈ labels S (x+h) :=
      (mem_labels _).mpr ⟨⟨hp,present,hk⟩,le_add_of_nonneg_right a.le⟩
    rw [if_pos present,Finset.sum_eq_single_of_mem (p,k) mem (fun i hi b =>
      isolated hp hk i ((mem_labels i).mp hi).1 b r)]
    simp only [second,hinge,add_sub_cancel_left,sub_self,max_eq_left a.le,
      sub_right_comm,zero_sub,max_eq_right (neg_nonpos.mpr a.le),max_self]
    ring
  rw [if_neg present]
  apply Finset.sum_eq_zero
  intro i hi
  have b := ((mem_labels i).mp hi).1
  exact isolated hp hk i b (fun e => present (e ▸ b).2.1) r

theorem present_iff (hp : p.Prime) (hk : 0 < k) (S : Set ℕ) (hr : 0 < r) :
    0 < second (signal S r) (knot p k) (width p k) ↔ p ∈ S := by
  rw [detect hp hk]
  have a : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  split
  · exact iff_of_true (by unfold width; positivity) (by assumption)
  simp_all

theorem late (hp : p.Prime) (B : ℝ) :
    ∃ k : ℕ, 0 < k ∧ B < knot p k - width p k := by
  have a : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨j,b⟩ := exists_nat_gt ((B+1)/Real.log p)
  refine ⟨j+1,by omega,?_⟩
  have e : width p (j+1) ≤ 1 := by
    unfold width
    exact div_le_self zero_le_one (by simp)
  rw [knot,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  linarith only [e,a,(div_lt_iff₀ a).mp b]

end
assert_kernel_only hinge_eq
assert_kernel_only mem_labels
assert_kernel_only unique_power
assert_kernel_only isolated
assert_kernel_only detect
assert_kernel_only present_iff
assert_kernel_only late
end TetraStereo.Combinatorics.Universal.Erasure.Echo
