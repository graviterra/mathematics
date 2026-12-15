import TetraStereo.Combinatorics.ArithmeticContrast
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Reconstructing a test from the products on lines

For a fixed test z every label it misses has exactly one representative w
with w(z) = 1. The missing product therefore needs no roots or quotients.
For positive integer weights the table is equivalent to the total together
with the nonzero line products. The counterexample below shows why positivity matters.
-/

namespace ArithmeticReconstruction

open scoped Classical
noncomputable section

variable {K E I M : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Normalization depends on the test, so no global choice of representatives
is needed. -/
theorem normal_form {v w : E →ₗ[K] K} {z : E} (h : w z = 1) :
    OnLine w v ↔ v z ≠ 0 ∧ w = (v z)⁻¹ • v := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    simp [h, hc, inv_smul_smul₀]
  · rintro ⟨hv, rfl⟩
    exact ⟨v z, hv, (smul_inv_smul₀ hv v).symm⟩

variable [Fintype K] [Fintype E]

def selectors (z : E) : Finset (E →ₗ[K] K) :=
  letI : Fintype (E →ₗ[K] K) :=
    Fintype.ofInjective (fun f : E →ₗ[K] K => (f : E → K)) DFunLike.coe_injective
  Finset.univ.filter fun w : E →ₗ[K] K => w z = 1

@[simp] theorem mem_selectors {w : E →ₗ[K] K} {z : E} :
    w ∈ selectors z ↔ w z = 1 := by simp [selectors]

theorem selector_ne {w : E →ₗ[K] K} {z : E} (h : w ∈ selectors z) : w ≠ 0 := by
  intro hw
  subst w
  simp at h

variable [DecidableEq K] [CommMonoid M]

theorem one_row (v : E →ₗ[K] K) (a : M) (z : E) :
    row v a z * ∏ w ∈ selectors z, selected w v a = a := by
  by_cases h : v z = 0
  · rw [row, if_pos h]
    have hp : (∏ w ∈ selectors z, selected w v a) = 1 := by
      apply Finset.prod_eq_one
      intro w hw
      simp [selected, normal_form (mem_selectors.mp hw), h]
    rw [hp, mul_one]
  · have hmem : (v z)⁻¹ • v ∈ selectors z := by simp [h]
    rw [row, if_neg h, one_mul, Finset.prod_eq_single_of_mem _ hmem]
    · simp [selected, normal_form (mem_selectors.mp hmem), h]
    · intro w hw ne
      simp [selected, normal_form (mem_selectors.mp hw), ne]

variable [Fintype I]

/-- The product over hits times the product over misses is the total. -/
theorem reconstruct (v : I → E →ₗ[K] K) (a : I → M) (z : E) :
    mass v a z * ∏ w ∈ selectors z, target w v a = ∏ i, a i := by
  unfold mass target
  rw [Finset.prod_comm (s := selectors z), ← Finset.prod_mul_distrib]
  exact Fintype.prod_congr _ _ fun i => one_row (v i) (a i) z

omit [Fintype E] [Fintype K] in
theorem zero_reading (v : I → E →ₗ[K] K) (a : I → M) : mass v a 0 = ∏ i, a i := by
  simp [mass, row]

theorem table_iff {J : Type*} [Fintype J] (v : I → E →ₗ[K] K) (a : I → ℕ)
    (v' : J → E →ₗ[K] K) (a' : J → ℕ) (ha : ∀ i, 0 < a i) :
    mass v a = mass v' a' ↔ (∏ i, a i) = (∏ j, a' j) ∧
      ∀ w : E →ₗ[K] K, w ≠ 0 → target w v a = target w v' a' := by
  constructor
  · intro eq
    constructor
    · simpa only [zero_reading] using congrFun eq 0
    intro w hw
    have hp : 0 < ∏ z, mass v a z := by
      apply Finset.prod_pos
      intro z _
      apply Finset.prod_pos
      intro i _
      unfold row
      split
      · exact ha i
      · exact Nat.zero_lt_one
    apply (unique_target hw v a hp _).mp
    rw [eq, product_identity hw]
  · rintro ⟨total, same⟩
    funext z
    have hp : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
    have hm := reconstruct v a z
    have he := Finset.prod_congr (s₁ := selectors z) rfl
      (fun w hw => same w (selector_ne hw))
    rw [← hm, he] at hp
    rw [he, total, ← reconstruct v' a' z] at hm
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hp) hm

omit [Fintype E] [Fintype K] in
/-- A zero weight can destroy the converse. The two lists have equal totals and
all the same nonzero line products. A test missing the zero weight separates them. -/
theorem zero_counterexample {w : E →ₗ[K] K} (hw : w ≠ 0) :
    ∃ (v : Bool → E →ₗ[K] K) (a b : Bool → ℕ),
      (∏ i, a i) = (∏ i, b i) ∧
      (∀ u : E →ₗ[K] K, u ≠ 0 → target u v a = target u v b) ∧
      mass v a ≠ mass v b := by
  refine ⟨(fun i => if i then w else 0), (fun i => if i then 0 else 1),
    (fun i => if i then 0 else 2), ?_, ?_, ?_⟩
  · simp
  · intro u hu
    have hn : ¬ OnLine u 0 := by
      rintro ⟨c,hc,he⟩
      obtain ⟨z,hz⟩ := normal hu
      have e := LinearMap.congr_fun he z
      exact hc (by simpa [hz] using e.symm)
    simp [target, selected, hn]
  · obtain ⟨z,hz⟩ := normal hw
    intro eq
    have e := congrFun eq z
    simp [mass, row, hz] at e

end

assert_kernel_only zero_counterexample
assert_kernel_only normal_form
assert_kernel_only one_row
assert_kernel_only reconstruct
assert_kernel_only zero_reading
assert_kernel_only table_iff

end ArithmeticReconstruction
