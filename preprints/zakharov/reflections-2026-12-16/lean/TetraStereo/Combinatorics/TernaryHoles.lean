import TetraStereo.Combinatorics.TernaryWronskian

/-! # A central coefficient survives in the product or in one deletion -/
namespace Zakharov.Plane
open Polynomial Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A B P : (ZMod p)[X]}

theorem low_half (P : (ZMod p)[X]) :
    (P %ₘ X^p).natDegree < p ∧ ∀ j < p, (P %ₘ X^p).coeff j = P.coeff j := by
  have h1 : (X : (ZMod p)[X])^p ≠ 1 := by
    intro eq
    have d := congrArg natDegree eq
    rw [natDegree_X_pow,natDegree_one] at d
    exact (Fact.out : p.Prime).ne_zero d
  have l := natDegree_modByMonic_lt P (monic_X_pow p) h1
  rw [natDegree_X_pow] at l
  refine ⟨l,fun j hj => ?_⟩
  have h := congrArg (fun u : (ZMod p)[X] => u.coeff j)
    (modByMonic_add_div P (monic_X_pow p))
  simpa only [coeff_add,coeff_X_pow_mul',if_neg (not_le.mpr hj),add_zero] using h

theorem deleted_factor (hp : 3 ≤ p) (a : A.natDegree ≤ 2)
    (b : B.coeff (p-1) = 0) (c : B.coeff (p-2) = 0) :
    A ∣ ((A*B) /ₘ X^p) := by
  obtain ⟨l,h⟩ := low_half B
  have sm : (B %ₘ X^p).natDegree < p-2 := by
    by_contra big
    have eq : (B %ₘ X^p).coeff (B %ₘ X^p).natDegree = 0 := by
      rw [h _ l]
      rcases show (B %ₘ X^p).natDegree = p-1 ∨ (B %ₘ X^p).natDegree = p-2 by omega
        with e|e
      · rwa [e]
      · rwa [e]
    have bz : B %ₘ X^p = 0 := leadingCoeff_eq_zero.mp eq
    rw [bz,natDegree_zero] at big
    omega
  refine ⟨B /ₘ X^p,?_⟩
  apply (div_modByMonic_unique _ (A*(B %ₘ X^p)) (monic_X_pow p) ⟨?_,?_⟩).1
  · rw [mul_left_comm (X^p) A,←mul_add,modByMonic_add_div B (monic_X_pow p)]
  · apply lt_of_le_of_lt degree_le_natDegree
    rw [degree_X_pow]
    have m := natDegree_mul_le (p:=A) (q:=B %ₘ X^p)
    have lt : (A*(B %ₘ X^p)).natDegree < p := by omega
    exact WithBot.coe_lt_coe.mpr lt

variable {ι : Type} {s : Finset ι} {f : ι → (ZMod p)[X]}

/-- The symbols are the dehomogenized second moments of the quadrilaterals.
Only simple rational roots are required. -/
theorem central_survives (hp : 3 ≤ p) (size : s.card = p-1)
    (deg : ∀ i ∈ s, 1 ≤ (f i).natDegree ∧ (f i).natDegree ≤ 2)
    (sep : ∀ i ∈ s, ∀ a, (f i).rootMultiplicity a ≤ 1) :
    (∏ i ∈ s, f i).coeff (p-1) ≠ 0 ∨
      ∃ j ∈ s, (∏ i ∈ s.erase j, f i).coeff (p-1) ≠ 0 ∨
        (∏ i ∈ s.erase j, f i).coeff (p-2) ≠ 0 := by
  classical
  by_contra! bad
  obtain ⟨zero,rest⟩ := bad
  let F := ∏ i ∈ s, f i
  have nz (i) (h : i ∈ s) : f i ≠ 0 := by
    intro eq
    have l := (deg i h).1
    rw [eq,natDegree_zero] at l
    omega
  have nf : F ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  have d : F.natDegree = ∑ i ∈ s, (f i).natDegree := natDegree_prod _ _ nz
  have l : p-1 ≤ F.natDegree := by
    simpa [← d,size] using sum_le_sum (s:=s) (fun i hi => (deg i hi).1)
  have u : F.natDegree ≤ (p-1)*2 := by
    simpa [← d,size] using sum_le_sum (s:=s) (fun i hi => (deg i hi).2)
  have hi : p ≤ F.natDegree := by
    by_contra lt
    have eq : F.natDegree = p-1 := by omega
    exact nf (leadingCoeff_eq_zero.mp (by change F.coeff F.natDegree = 0; rw [eq]; exact zero))
  have he : F = X^p * (F /ₘ X^p) + F %ₘ X^p :=
    (add_comm _ _).trans (modByMonic_add_div F (monic_X_pow p)) |>.symm
  have dv (i) (mem : i ∈ s) : f i ∣ (F /ₘ X^p) := by
    unfold F
    rw [← mul_prod_erase s f mem]
    exact deleted_factor hp (deg i mem).2 (rest i mem).1 (rest i mem).2
  have rem := (low_half F).1
  have na : F /ₘ X^p ≠ 0 := by
    intro z
    rw [z,mul_zero,zero_add] at he
    exact hi.not_gt (he.symm ▸ rem)
  apply force_power (P:=F) (fun a => (simple_product nz sep a).trans_lt (by omega)) nf na
    _ rem he (logarithmic dv)
  rw [natDegree_divByMonic F (monic_X_pow p),natDegree_X_pow]
  omega

assert_kernel_only low_half
assert_kernel_only deleted_factor
assert_kernel_only central_survives
#print axioms Zakharov.Plane.central_survives
end Zakharov.Plane
