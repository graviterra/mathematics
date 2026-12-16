import TetraStereo.KernelOnly
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # A new prime square root cannot lie in the earlier field

Track one prime q occurring to odd order. When a square descends through
a quadratic extension by √p, its radicand either stays the same or picks up
one factor p. A distinct prime q of order one keeps that order throughout.
-/
namespace TetraStereo.Combinatorics.Universal.Rail
open IntermediateField
noncomputable section

def roots (S : Finset ℕ) : IntermediateField ℚ ℝ :=
  adjoin ℚ ((fun p : ℕ => Real.sqrt p) '' (S : Set ℕ))

theorem root_mem {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    Real.sqrt p ∈ roots S := subset_adjoin ℚ _ ⟨p,hp,rfl⟩

theorem integral_root (p : ℕ) : IsIntegral ℚ (Real.sqrt (p:ℝ)) := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  simpa using (isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := (p : ℚ)))

theorem split_root {S : Finset ℕ} {p : ℕ} {x : ℝ} (hx : x ∈ roots (insert p S)) :
    ∃ a ∈ roots S, ∃ b ∈ roots S, x = a + b*Real.sqrt p := by
  change x ∈ (roots (insert p S)).toSubalgebra at hx
  unfold roots at hx
  rw [adjoin_toSubalgebra_of_isAlgebraic (by
    rintro _ ⟨n,_,rfl⟩
    exact (integral_root n).isAlgebraic)] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨n,hn,rfl⟩ := h
    rcases Finset.mem_insert.mp hn with rfl|h
    · exact ⟨0,zero_mem _,1,one_mem _,by simp⟩
    exact ⟨_,root_mem h,0,zero_mem _,by simp⟩
  | algebraMap r => exact ⟨_,_root_.algebraMap_mem _ r,0,zero_mem _,by simp⟩
  | add x y _ _ i j =>
    obtain ⟨a,ha,b,hb,rfl⟩ := i
    obtain ⟨c,hc,d,hd,rfl⟩ := j
    exact ⟨_,add_mem ha hc,_,add_mem hb hd,by ring⟩
  | mul x y _ _ i j =>
    obtain ⟨a,ha,b,hb,rfl⟩ := i
    obtain ⟨c,hc,d,hd,rfl⟩ := j
    refine ⟨a*c + b*d*p,add_mem (mul_mem ha hc) (mul_mem (mul_mem hb hd) (_root_.natCast_mem _ _)),
      a*d+b*c,add_mem (mul_mem ha hd) (mul_mem hb hc),?_⟩
    linear_combination b*d*Real.sq_sqrt (Nat.cast_nonneg p)

theorem no_square {S : Finset ℕ} (prime : ∀ p ∈ S, Nat.Prime p)
    {q : ℕ} (hq : q.Prime) (fresh : q ∉ S)
    {m : ℕ} (hm : ¬ q ∣ m) {x : ℝ} (hx : x ∈ roots S) (eq : x^2 = ↑(q*m : ℕ)) : False := by
  induction S using Finset.induction_on generalizing q m x with
  | empty =>
    have bot : roots ∅ = ⊥ := by simp [roots]
    rw [bot,mem_bot] at hx
    obtain ⟨y,rfl⟩ := hx
    have f : y^2 = (↑(q*m : ℕ) : ℚ) := by
      apply (algebraMap ℚ ℝ).injective
      rw [map_pow,map_natCast,eq]
    obtain ⟨z,h⟩ := Rat.isSquare_natCast_iff.mp (show IsSquare (↑(q*m : ℕ) : ℚ)
      from ⟨y,by rw [← sq,f]⟩)
    obtain ⟨t,rfl⟩ := hq.dvd_of_dvd_pow (show q ∣ z^2 by rw [sq,← h]; exact dvd_mul_right _ _)
    apply hm
    exact ⟨t*t,Nat.eq_of_mul_eq_mul_left hq.pos (by rw [h]; ring)⟩
  | @insert p S hp ih =>
    have old : ∀ s ∈ S, Nat.Prime s := fun _ h => prime _ (Finset.mem_insert_of_mem h)
    have pp := prime p (Finset.mem_insert_self _ _)
    obtain ⟨diff,notin⟩ := not_or.mp (fun h => fresh (Finset.mem_insert.mpr h))
    obtain ⟨a,ha,b,hb,rfl⟩ := split_root hx
    have prod : 2*a*b*Real.sqrt p = ↑(q*m : ℕ) - a^2 - b^2*p := by
      linear_combination eq - b^2 * Real.sq_sqrt (Nat.cast_nonneg p)
    by_cases z : 2*a*b = 0
    · have cases : a = 0 ∨ b = 0 := by simpa using z
      rcases cases with h|h
      · have fresh' : ¬ q ∣ m*p := fun h => (hq.dvd_mul.mp h).elim hm
          (fun t => diff ((Nat.prime_dvd_prime_iff_eq hq pp).mp t))
        apply ih old hq notin fresh' (mul_mem hb (_root_.natCast_mem _ p))
        rw [h,zero_add,mul_pow,Real.sq_sqrt (Nat.cast_nonneg p)] at eq
        rw [← mul_assoc q m p,Nat.cast_mul,← eq]
        ring
      rw [h,zero_mul,add_zero] at eq
      exact ih old hq notin hm ha eq
    have h : Real.sqrt p ∈ roots S := by
      rw [← mul_div_cancel_left₀ (Real.sqrt p) z,prod]
      exact div_mem (sub_mem (sub_mem (_root_.natCast_mem _ _) (pow_mem ha _))
        (mul_mem (pow_mem hb _) (_root_.natCast_mem _ _))) (mul_mem (mul_mem (by simp) ha) hb)
    exact ih old pp hp pp.not_dvd_one h (by simp [Real.sq_sqrt])

assert_kernel_only split_root
assert_kernel_only no_square
end
end TetraStereo.Combinatorics.Universal.Rail
