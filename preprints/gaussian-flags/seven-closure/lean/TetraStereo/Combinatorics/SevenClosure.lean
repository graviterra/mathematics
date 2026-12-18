import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Finite and algebraic parts of the mixed-characteristic construction.
The full probabilistic and limiting arguments are in the accompanying notes. -/

namespace Graviterra.SevenClosure
open Finset

section Tensor

variable {ι : Type} [DecidableEq ι] {N : ℕ}

/-- Every missing occupied slot contributes at least one factor of two. -/
theorem entryDivisibility (s a b : Finset ι) (ha : a ⊆ s)
    (f : ι → ZMod (2^N)) (lost : ∀ i ∈ a \ b, 2 ∣ f i) :
    (2 : ZMod (2^N)) ^ (a \ b).card ∣ ∏ i ∈ s, f i := by
  have h : a \ b ⊆ s := (sdiff_subset).trans ha
  have h₁ : (∏ _i ∈ a \ b, (2 : ZMod (2^N))) ∣ ∏ i ∈ a \ b, f i :=
    prod_dvd_prod_of_dvd _ _ lost
  rw [prod_const] at h₁
  exact h₁.trans ⟨∏ i ∈ s \ (a \ b), f i, by rw [mul_comm, prod_sdiff h]⟩

/-- A matrix entry that would lower the count by N or more vanishes. -/
theorem vanishedEntry (s a b : Finset ι) (ha : a ⊆ s)
    (f : ι → ZMod (2^N)) (lost : ∀ i ∈ a \ b, 2 ∣ f i)
    (drop : b.card + N ≤ a.card) : (∏ i ∈ s, f i) = 0 := by
  have hcard : a.card ≤ (a \ b).card + b.card := card_le_card_sdiff_add_card
  have hn : N ≤ (a \ b).card := by omega
  have hzero : (2 : ZMod (2^N)) ^ N = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^N)
  have hh := (entryDivisibility s a b ha f lost)
  rw [← Nat.add_sub_of_le hn, pow_add, hzero, zero_mul] at hh
  exact zero_dvd_iff.mp hh

/-- The result holds for arbitrary linear combinations of all columns
of an upper cut, so no enumeration of the exponentially many words is needed. -/
theorem vanishedRows {α : Type} (s : Finset ι) (cols : Finset α)
    (a : α → Finset ι) (b : Finset ι) (k : ℕ)
    (f : α → ι → ZMod (2^N)) (coeff : α → ZMod (2^N))
    (support : ∀ x ∈ cols, a x ⊆ s) (cut : ∀ x ∈ cols, k ≤ (a x).card)
    (lost : ∀ x ∈ cols, ∀ i ∈ a x \ b, 2 ∣ f x i)
    (below : b.card + N ≤ k) :
    (∑ x ∈ cols, coeff x * ∏ i ∈ s, f x i) = 0 := by
  apply sum_eq_zero
  intro x hx
  rw [vanishedEntry s (a x) b (support x hx) (f x) (lost x hx)
    (below.trans (cut x hx)), mul_zero]

end Tensor

section Functions

variable {Ω A B C : Type} [Fintype Ω] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Arbitrary postprocessing of two small-image functions. -/
theorem combineRange (f : Ω → A) (g : Ω → B) (p : A → B → C) :
    (univ.image (fun w => p (f w) (g w))).card ≤
      (univ.image f).card * (univ.image g).card := by
  let t := (univ.image f) ×ˢ (univ.image g)
  have H : univ.image (fun w => p (f w) (g w)) ⊆ t.image (fun z => p z.1 z.2) := by
    intro y hy
    obtain ⟨w, _, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(f w, g w), mem_product.mpr
      ⟨mem_image_of_mem f (mem_univ w), mem_image_of_mem g (mem_univ w)⟩, rfl⟩
  exact (card_le_card H).trans (card_image_le.trans_eq (card_product _ _))

/-- Subtract one representative per attained coset. No additive section is used. -/
theorem correct [AddCommGroup A] [AddCommGroup B] (q : A →+ B)
    (f : Ω → A) : ∃ g : Ω → A, (∀ w, q (g w) = 0) ∧
      (univ.image (fun w => f w - g w)).card ≤ (univ.image (q ∘ f)).card := by
  classical
  let r : B → A := fun b => if h : ∃ a, q a = b then Classical.choose h else 0
  have hr : ∀ w, q (r (q (f w))) = q (f w) := by
    intro w
    have h : ∃ a, q a = q (f w) := ⟨_, rfl⟩
    simp only [r, dif_pos h, Classical.choose_spec h]
  refine ⟨fun w => f w - r (q (f w)), fun w => ?_, ?_⟩
  · simp [hr]
  · have eq : (fun w => f w - (f w - r (q (f w)))) = r ∘ (q ∘ f) := by
      ext w
      simp
    rw [eq, ← image_image]
    exact card_image_le

end Functions

section Bounds

theorem liftingDefect (old new oldKer newKer oldSub newSub image : ℝ)
    (s : old = oldKer - oldSub) (t : new = newKer - newSub)
    (loss : old - image ≤ 2*oldKer - newKer) :
    new - 2*image ≤ (2*oldKer - newKer) + (2*oldSub - newSub) := by
  linarith

theorem binMultiplication {ι : Type} (s : Finset ι) (x : ℝ) (p h : ι → ℝ) :
    (∑ i ∈ s, h i * (p i * x)) = x * (∑ i ∈ s, h i * p i) := by
  simp only [← mul_assoc, ← Finset.sum_mul, mul_comm x]

end Bounds

end Graviterra.SevenClosure
#print axioms Graviterra.SevenClosure.entryDivisibility
#print axioms Graviterra.SevenClosure.vanishedEntry
#print axioms Graviterra.SevenClosure.vanishedRows
#print axioms Graviterra.SevenClosure.combineRange
#print axioms Graviterra.SevenClosure.correct
#print axioms Graviterra.SevenClosure.liftingDefect
#print axioms Graviterra.SevenClosure.binMultiplication

namespace Graviterra.SevenClosure

/-- An elementary estimate for the largest binomial mass in 2h slots. -/
theorem central (h : ℕ) :
    (2*h+1) * (h.centralBinom)^2 ≤ 16^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (h+1)^2 by positivity)
    calc
      _ = (2*h+3) * ((h+1)*(h+1).centralBinom)^2 := by ring
      _ = (4*((2*h+3)*(2*h+1))) * ((2*h+1)*h.centralBinom^2) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (16*(h+1)^2) * (16^h) := by
        apply Nat.mul_le_mul _ ih
        nlinarith
      _ = _ := by ring

/-- For N=n, m=2 n⁴ the uniform symmetric rank cost bounded by
(n−1) times any individual bin mass is at most 1/n. -/
theorem scaledBin (n k : ℕ) :
    n * ((n-1) * Nat.choose (2*n^4) k) ≤ 2^(2*n^4) := by
  have bound : n*(n-1) ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [← mul_assoc]
  calc
    _ ≤ n^2 * (n^4).centralBinom :=
      Nat.mul_le_mul bound (Nat.choose_le_centralBinom k _)
    _ ≤ 2^(2*n^4) := by
      have hs : (n^2 * (n^4).centralBinom)^2 ≤ (2^(2*n^4))^2 := by
        calc
          _ = n^4 * (n^4).centralBinom^2 := by ring
          _ ≤ (2*n^4+1) * (n^4).centralBinom^2 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 16^(n^4) := central _
          _ = (2^(2*n^4))^2 := by rw [pow_mul, ← pow_mul, Nat.mul_comm (n^4), pow_mul]; rfl
      by_contra! h
      exact (not_lt_of_ge hs) (Nat.pow_lt_pow_left h (by decide))

/-- The two integral representatives differ by twice an explicit vector. -/
theorem seventhLifts :
    ((-1,1,-1) : ℤ × ℤ × ℤ) =
    ((-1,-1,1) : ℤ × ℤ × ℤ) + (2:ℤ) • ((0,1,-1) : ℤ × ℤ × ℤ) := by decide

end Graviterra.SevenClosure
#print axioms Graviterra.SevenClosure.central
#print axioms Graviterra.SevenClosure.scaledBin
#print axioms Graviterra.SevenClosure.seventhLifts
