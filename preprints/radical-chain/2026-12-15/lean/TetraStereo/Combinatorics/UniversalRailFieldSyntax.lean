import TetraStereo.Combinatorics.UniversalRailFieldBase

/-! # Expressions in rational numbers and prime radicals

Conj p f x y is a derivation that the same expression yields x using
positive roots and y after changing the designated root signs. The
derivation can reuse any root any number of times.
-/
namespace TetraStereo.Combinatorics.Universal.Rail
open Polynomial

variable {ι : Type} {p : ι → ℕ} {f : ι → Bool} {x y z w : ℝ}

inductive Conj (p : ι → ℕ) (f : ι → Bool) : ℝ → ℝ → Prop
  | const (r : ℚ) : Conj p f (r:ℝ) (r:ℝ)
  | root (i : ι) : Conj p f (Real.sqrt (p i))
      (if f i then -Real.sqrt (p i) else Real.sqrt (p i))
  | add {x y z w} : Conj p f x y → Conj p f z w → Conj p f (x+z) (y+w)
  | mul {x y z w} : Conj p f x y → Conj p f z w → Conj p f (x*z) (y*w)

namespace Conj

theorem zero : Conj p f 0 0 := by simpa using (const (p := p) (f := f) 0)
theorem one : Conj p f 1 1 := by simpa using (const (p := p) (f := f) 1)

theorem neg (h : Conj p f x y) : Conj p f (-x) (-y) := by
  simpa using (const (-1)).mul h

theorem sub (h : Conj p f x y) (k : Conj p f z w) : Conj p f (x-z) (y-w) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem pow (h : Conj p f x y) (n : ℕ) : Conj p f (x^n) (y^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {α : Type} (s : Finset α) {u v : α → ℝ}
    (h : ∀ i ∈ s, Conj p f (u i) (v i)) :
    Conj p f (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))

theorem prod {α : Type} (s : Finset α) {u v : α → ℝ}
    (h : ∀ i ∈ s, Conj p f (u i) (v i)) :
    Conj p f (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))

theorem integral (h : Conj p f x y) : IsIntegral ℚ x := by
  induction h with
  | const q => exact isIntegral_algebraMap (x := q)
  | root i => exact integral_root _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

theorem eval (h : Conj p f x y) (P : Polynomial ℚ) : Conj p f (aeval x P) (aeval y P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ih jh => rw [map_add,map_add]; exact ih.add jh
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,aeval_C,aeval_C,aeval_X,aeval_X]
    exact (const q).mul (h.pow n)

assert_kernel_only integral
assert_kernel_only eval
end Conj
end TetraStereo.Combinatorics.Universal.Rail
