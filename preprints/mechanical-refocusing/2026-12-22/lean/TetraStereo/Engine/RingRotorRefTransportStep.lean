import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportDD

/-! # A sharp finite lower bound from a single empty gap -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

def jump (k j : ℕ) : ℝ := if j ≤ k then 0 else 1

/-- Count the routes to the gap in the divided-difference recursion.
Every denominator is at most the diameter. -/
theorem jump_lower {x : ℕ → ℝ} (hx : StrictMono x) {W : ℝ} (hw : 0 < W)
    (i d k : ℕ) (hi : i ≤ k) (hk : k ≤ i+d) (hd : x (i+(d+1)) - x i ≤ W) :
    (d.choose (k-i) : ℝ) ≤
      W^(d+1) * ((-1:ℝ)^(i+d-k) * dd x i (d+1) (jump k)) := by
  induction d generalizing i with
  | zero =>
    have h : k = i := by omega
    subst k
    simp only [dd,jump,Nat.add_zero,Nat.sub_self,Nat.choose_self,Nat.cast_one,
      pow_zero,one_mul,if_pos (le_refl _),if_neg (show ¬i+1 ≤ i by omega),sub_zero]
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (span_pos hx i 0),one_mul]
    simpa using hd
  | succ d ih =>
    let L := (if k = i then 0 else (d.choose (k-(i+1)) : ℝ))
    have hL : L ≤ W^(d+1) * ((-1:ℝ)^(i+(d+1)-k) * dd x (i+1) (d+1) (jump k)) := by
      by_cases e : k = i
      · rw [dd_const x (i+1) d (jump k) 1 (fun a h _ => if_neg (by omega))]
        simp [L,e]
      · have H := ih (i+1) (by omega) (by omega)
          (by rw [show i+1+(d+1) = i+(d+1+1) by omega]
              exact (sub_le_sub_left (hx.monotone (Nat.le_succ _)) _).trans hd)
        rwa [show i+1+d = i+(d+1) by omega,← show L = (d.choose (k-(i+1)):ℝ) from if_neg e] at H
    have hR : (d.choose (k-i) : ℝ) ≤
        -(W^(d+1) * ((-1:ℝ)^(i+(d+1)-k) * dd x i (d+1) (jump k))) := by
      by_cases e : k ≤ i+d
      · have H := ih i hi e ((sub_le_sub_right (hx.monotone (show i+(d+1) ≤ i+(d+1+1) by omega)) _).trans hd)
        rw [show i+(d+1)-k = i+d-k+1 by omega,pow_succ (-1:ℝ),mul_neg_one,neg_mul,mul_neg,neg_neg]
        exact H
      rw [dd_const x i d (jump k) 0 (fun a _ h => if_pos (by omega)),Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have e : ((d+1).choose (k-i) : ℝ) = L + (d.choose (k-i):ℝ) := by
      by_cases eq : k = i
      · simp [L,eq]
      unfold L
      rw [if_neg eq,show k-i = k-(i+1)+1 by omega,Nat.choose_succ_succ',Nat.cast_add]
    have hh := add_le_add hL hR
    rw [← e,← sub_eq_add_neg,← mul_sub,← mul_sub] at hh
    rw [dd,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (span_pos hx _ _)]
    apply (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans
    rw [pow_succ W (d+1),mul_right_comm (W^(d+1)) W]
    exact mul_le_mul_of_nonneg_right hh hw.le

theorem jump_abs {x : ℕ → ℝ} (hx : StrictMono x) {W : ℝ} (hw : 0 < W)
    (d k : ℕ) (hk : k ≤ d) (hd : x (d+1) - x 0 ≤ W) :
    (d.choose k : ℝ) ≤ W^(d+1) * |dd x 0 (d+1) (jump k)| := by
  have e := jump_lower hx hw 0 d k (by omega) (by omega) (by simpa using hd)
  rw [Nat.sub_zero] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hw.le _)
  apply (le_abs_self _).trans
  simp [abs_mul,abs_pow]

assert_kernel_only jump_abs
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
