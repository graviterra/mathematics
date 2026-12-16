import TetraStereo.KernelOnly
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Span

/-!
# One extra shift certifies the univariate input ideal

Work modulo a pivot P by including its arbitrary multiples. Once X^l Q
is in the column span, the first l shifts of Q generate a space closed
under polynomial multiplication. The finite matrix rank tests for the
premises of the certificate are separate from this algebraic implication.
-/
namespace Zakharov.ShiftIdeal
open Polynomial
variable {K : Type*} [Field K] {P Q f : K[X]} {l : ℕ}

def cols (P Q : K[X]) (l : ℕ) : Submodule K K[X] :=
  Submodule.span K (Set.range (fun A : K[X] => A * P) ∪
    (fun i : ℕ => X^i * Q) '' Set.Iio l)

theorem pivot (P Q : K[X]) (l : ℕ) (A : K[X]) : A*P ∈ cols P Q l :=
  Submodule.subset_span (Or.inl ⟨A,rfl⟩)

theorem shift (P Q : K[X]) {i : ℕ} (hi : i < l) : X^i * Q ∈ cols P Q l :=
  Submodule.subset_span (Or.inr ⟨i,hi,rfl⟩)

theorem closed_X (next : X^l * Q ∈ cols P Q l)
    (hf : f ∈ cols P Q l) : X*f ∈ cols P Q l := by
  unfold cols at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨A,rfl⟩ | ⟨i,hi,rfl⟩
    · rw [← mul_assoc]
      exact pivot _ _ _ _
    · rw [← mul_assoc, ← pow_succ']
      change i < l at hi
      rcases (Nat.lt_or_eq_of_le hi) with h | h
      · exact shift P Q h
      · rw [show i+1 = l from h]
        exact next
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf => rw [← C_mul', mul_left_comm, C_mul']; exact Submodule.smul_mem _ a hf

theorem closed_mul (next : X^l * Q ∈ cols P Q l)
    (hf : f ∈ cols P Q l) (A : K[X]) : A*f ∈ cols P Q l := by
  induction A using Polynomial.induction_on' with
  | add A B ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, C_mul']
    apply Submodule.smul_mem
    induction n with
    | zero => rwa [pow_zero, one_mul]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact closed_X next ih

/-- No shifts beyond the very next one and no shifted input tests are needed. -/
theorem certificate {F : Set K[X]} (hP : P ∈ F) (hQ : Q ∈ Ideal.span F)
    (next : X^l * Q ∈ cols P Q l) (inputs : ∀ a ∈ F, a ∈ cols P Q l) :
    f ∈ cols P Q l ↔ f ∈ Ideal.span F := by
  constructor
  · intro hf
    unfold cols at hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      rcases h with ⟨A,rfl⟩ | ⟨i,_,rfl⟩
      · exact Ideal.mul_mem_left _ A (Ideal.subset_span hP)
      · exact Ideal.mul_mem_left _ _ hQ
    | zero => exact Ideal.zero_mem _
    | add _ _ _ _ ha hb => exact Ideal.add_mem _ ha hb
    | smul a _ _ hf =>
      rw [← C_mul']
      exact Ideal.mul_mem_left _ _ hf
  · intro hf
    change f ∈ Submodule.span K[X] F at hf
    induction hf using Submodule.span_induction with
    | mem a h => exact inputs a h
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul a _ _ hf => exact closed_mul next hf a

theorem allowed_linear_root {F : Set K[X]} {t : K} {G : K[X]}
    (inputs : ∀ a ∈ F, a ∈ cols P Q l) (guard : G ∉ cols P Q l)
    (linear : ∀ a, a ∈ cols P Q l ↔ X-C t ∣ a) :
    (∀ a ∈ F, a.eval t = 0) ∧ G.eval t ≠ 0 := by
  exact ⟨fun a ha => dvd_iff_isRoot.mp ((linear a).mp (inputs a ha)),
    fun h => guard ((linear G).mpr (dvd_iff_isRoot.mpr h))⟩

/-- Each differentiated linear factor loses at most one copy of the root.
The guard restores it, including at repeated roots. -/
theorem restores {h G : K[X]} (split : h.Splits)
    (kill : ∀ t : K, h.eval t = 0 → G.eval t = 0) :
    h ∣ G * derivative h := by
  unfold Splits at split
  induction split using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · simp
    · have hdiv : X - C (-a) ∣ G := dvd_iff_isRoot.mpr (kill (-a) (by simp))
      rw [map_neg, sub_neg_eq_add] at hdiv
      exact dvd_mul_of_dvd_left hdiv _
  | one => exact one_dvd _
  | mul f g _ _ hf hg =>
    specialize hf (fun t h => kill t (by simp [h]))
    specialize hg (fun t h => kill t (by simp [h]))
    rw [derivative_mul, mul_add, ← mul_assoc, mul_left_comm G f]
    exact dvd_add (mul_dvd_mul hf dvd_rfl) (mul_dvd_mul dvd_rfl hg)

/-- The target implication of the derivative-column test. -/
theorem allowed_split_root {F : Set K[X]} {h G : K[X]} (split : h.Splits)
    (inputs : ∀ a ∈ F, a ∈ cols P Q l)
    (gcd : ∀ a, a ∈ cols P Q l ↔ h ∣ a)
    (hf : f ∈ F) (guard : G * derivative f ∉ cols P Q l) :
    ∃ t : K, (∀ a ∈ F, a.eval t = 0) ∧ G.eval t ≠ 0 := by
  by_contra hn
  have kill : ∀ t : K, h.eval t = 0 → G.eval t = 0 := by
    intro t ht
    by_contra hg
    apply hn
    refine ⟨t, ?_, hg⟩
    intro a ha
    obtain ⟨A,rfl⟩ := (gcd a).mp (inputs a ha)
    simp [ht]
  apply guard
  apply (gcd _).mpr
  obtain ⟨B,rfl⟩ := (gcd f).mp (inputs f hf)
  rw [derivative_mul, mul_add, ← mul_assoc, mul_left_comm G h]
  exact dvd_add (dvd_mul_of_dvd_left (restores split kill) _) (dvd_mul_right _ _)

assert_kernel_only certificate
assert_kernel_only allowed_linear_root
assert_kernel_only allowed_split_root
#print axioms Zakharov.ShiftIdeal.certificate
#print axioms Zakharov.ShiftIdeal.allowed_split_root
end Zakharov.ShiftIdeal
