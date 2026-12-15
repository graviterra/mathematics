import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import TetraStereo.KernelOnly

/-!
# Arithmetic reconstruction from directional products

A nonzero linear form picks a hyperplane. Splitting off its transverse coordinate
explains cancellation, including for repeated labels and labels equal to zero.
The proof works over every finite field and in every finite vector space.
-/

namespace ArithmeticReconstruction

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The tests perpendicular to the target. This includes the zero test. -/
abbrev Plane (w : E →ₗ[K] K) := {x : E // w x = 0}

/-- A nonzero label on the target line. -/
def OnLine (w v : E →ₗ[K] K) : Prop := ∃ c : K, c ≠ 0 ∧ v = c • w

theorem normal {w : E →ₗ[K] K} (hw : w ≠ 0) : ∃ u, w u = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, w x ≠ 0 := by
    by_contra! h
    exact hw (LinearMap.ext h)
  exact ⟨(w x)⁻¹ • x, by simp [hx]⟩

/-- A change of variables with inverse given by subtracting the transverse part. -/
def chart (w : E →ₗ[K] K) (u : E) (hu : w u = 1) : Plane w × K ≃ E where
  toFun p := p.1.val + p.2 • u
  invFun x := (⟨x - w x • u, by simp [hu]⟩, w x)
  left_inv := by
    rintro ⟨⟨x, hx⟩, t⟩
    simp [hx, hu]
  right_inv x := by simp

/-- Separation is derived, not an assumption of independent labels. -/
theorem transverse {w v : E →ₗ[K] K} (hw : w ≠ 0) (h : ¬ OnLine w v) :
    ∃ u, w u = 1 ∧ v u = 0 := by
  obtain ⟨a, ha⟩ := normal hw
  by_cases hv : v a = 0
  · exact ⟨a, ha, hv⟩
  have : ∃ x, v x ≠ v a * w x := by
    by_contra! hall
    exact h ⟨v a, hv, LinearMap.ext fun x => hall x⟩
  obtain ⟨x, hx⟩ := this
  let y := x - w x • a
  have hy : v y ≠ 0 := by
    simpa [y, sub_ne_zero, mul_comm] using hx
  have wy : w y = 0 := by simp [y, ha]
  exact ⟨a - (v a / v y) • y, by simp [ha, wy], by simp [hy]⟩

variable [Fintype K] [DecidableEq K] [Fintype E]

theorem plane_size {w : E →ₗ[K] K} (hw : w ≠ 0) :
    Fintype.card (Plane w) * Fintype.card K = Fintype.card E := by
  obtain ⟨u, hu⟩ := normal hw
  exact (Fintype.card_prod _ _).symm.trans (Fintype.card_congr (chart w u hu))

theorem coordinate_size {k : ℕ} {w : (Fin (k+1) → K) →ₗ[K] K} (hw : w ≠ 0) :
    Fintype.card (Plane w) = Fintype.card K ^ k := by
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := K))
  rw [plane_size hw, Fintype.card_fun, Fintype.card_fin, pow_succ]

variable {M : Type*} [CommMonoid M]

theorem prod_invariant (w : E →ₗ[K] K) {u : E} (hu : w u = 1) (f : E → M)
    (hf : ∀ x (t : K), f (x + t • u) = f x) :
    (∏ z : Plane w, f z.val) ^ Fintype.card K = ∏ z, f z := by
  rw [← (chart w u hu).prod_comp f, Fintype.prod_prod_type, ← Finset.prod_pow]
  apply Fintype.prod_congr
  intro z
  change _ = ∏ t : K, f (z.val + t • u)
  simp [hf]

theorem prod_off_line {w v : E →ₗ[K] K} (hw : w ≠ 0) (h : ¬ OnLine w v)
    (f : K → M) :
    (∏ z : Plane w, f (v z.val)) ^ Fintype.card K = ∏ z, f (v z) := by
  obtain ⟨u, hu, hv⟩ := transverse hw h
  exact prod_invariant w hu (fun x => f (v x)) (fun x t => by simp [hv])

variable {A : Type*} [AddCommMonoid A]

theorem sum_invariant (w : E →ₗ[K] K) {u : E} (hu : w u = 1) (f : E → A)
    (hf : ∀ x (t : K), f (x + t • u) = f x) :
    Fintype.card K • (∑ z : Plane w, f z.val) = ∑ z, f z := by
  rw [← (chart w u hu).sum_comp f, Fintype.sum_prod_type,
    ← Finset.card_univ, ← Finset.sum_const, Finset.sum_comm]
  apply Fintype.sum_congr
  intro z
  change _ = ∑ t : K, f (z.val + t • u)
  simp only [hf]

/-- Note 194, section 1. Arbitrary functions of an off-line form cancel. -/
theorem sum_off_line {w v : E →ₗ[K] K} (hw : w ≠ 0) (h : ¬ OnLine w v)
    (f : K → A) :
    Fintype.card K • (∑ z : Plane w, f (v z.val)) = ∑ z, f (v z) := by
  obtain ⟨u, hu, hv⟩ := transverse hw h
  exact sum_invariant w hu (fun x => f (v x)) (fun x t => by simp [hv])

/-- Note 194, section 1. A reading insensitive to one active coordinate cancels. -/
theorem sum_missing {J : Type*} [Fintype J] [DecidableEq J]
    (w : (J → K) →ₗ[K] K) (j : J)
    (hw : w (Pi.single j 1) ≠ 0) (f : (J → K) → A)
    (hf : ∀ x y, (∀ i, i ≠ j → x i = y i) → f x = f y) :
    Fintype.card K • (∑ z : Plane w, f z.val) = ∑ z, f z := by
  let u : J → K := (w (Pi.single j 1))⁻¹ • (Pi.single j 1 : J → K)
  have hu : w u = 1 := by simp [u, hw]
  apply sum_invariant w hu f
  intro x t
  apply hf
  intro i hi
  simp [u, hi]

noncomputable section
open scoped Classical

def row (v : E →ₗ[K] K) (a : M) (x : E) : M := if v x = 0 then a else 1

def selected (w v : E →ₗ[K] K) (a : M) : M := if OnLine w v then a else 1

/-- A nonzero form hits the zero value once along every transverse line. -/
theorem full_prod {v : E →ₗ[K] K} (hv : v ≠ 0) (a : M) :
    (∏ z, row v a z) = a ^ Fintype.card (Plane v) := by
  obtain ⟨u, hu⟩ := normal hv
  rw [← (chart v u hu).prod_comp (row v a), Fintype.prod_prod_type]
  calc
    _ = ∏ _ : Plane v, a := by
      apply Fintype.prod_congr
      intro x
      change (∏ t : K, row v a (x.val + t • u)) = a
      simp [row, x.property, hu]
    _ = _ := by simp

theorem row_identity {w : E →ₗ[K] K} (hw : w ≠ 0) (v : E →ₗ[K] K) (a : M) :
    (∏ z : Plane w, row v a z.val) ^ Fintype.card K =
      (∏ z, row v a z) * (selected w v a) ^
        (Fintype.card (Plane w) * (Fintype.card K - 1)) := by
  by_cases h : OnLine w v
  · rw [selected, if_pos h]
    obtain ⟨c, hc, rfl⟩ := h
    have hrow : row (c • w) a = row w a := by
      funext z
      simp [row, hc]
    rw [hrow, full_prod hw]
    have he : Fintype.card (Plane w) * Fintype.card K =
        Fintype.card (Plane w) + Fintype.card (Plane w) * (Fintype.card K - 1) := by
      have e : 1 + (Fintype.card K - 1) = Fintype.card K := by
        have := Fintype.card_pos (α := K)
        omega
      simpa [Nat.mul_add] using (congrArg (Fintype.card (Plane w) * ·) e).symm
    have hp : (∏ z : Plane w, row w a z.val) = a ^ Fintype.card (Plane w) := by
      simp [row]
    rw [hp, ← pow_mul, he, pow_add]
  · rw [selected, if_neg h, one_pow, mul_one]
    exact prod_off_line hw h (fun r => if r = 0 then a else 1)

variable {I : Type*} [Fintype I]

/-- Products over the indexed family, with no assumption of distinct labels. -/
def mass (v : I → E →ₗ[K] K) (a : I → M) (x : E) : M := ∏ i, row (v i) (a i) x

def target (w : E →ₗ[K] K) (v : I → E →ₗ[K] K) (a : I → M) : M :=
  ∏ i, selected w (v i) (a i)

/-- Note 196, section 1, with no division or logarithms. -/
theorem product_identity {w : E →ₗ[K] K} (hw : w ≠ 0) (v : I → E →ₗ[K] K) (a : I → M) :
    (∏ z : Plane w, mass v a z.val) ^ Fintype.card K =
      (∏ z, mass v a z) * (target w v a) ^
        (Fintype.card (Plane w) * (Fintype.card K - 1)) := by
  unfold mass target
  rw [Finset.prod_comm, Finset.prod_comm (s := (Finset.univ : Finset E)),
      ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Fintype.prod_congr _ _ fun i => row_identity hw (v i) (a i)

/-- No distinctness or independence is needed to recover the targeted product
from the pair of integer products, provided the full product is positive. -/
theorem unique_target {w : E →ₗ[K] K} (hw : w ≠ 0) (v : I → E →ₗ[K] K)
    (a : I → ℕ) (hpos : 0 < ∏ z, mass v a z) (t : ℕ) :
    (∏ z : Plane w, mass v a z.val) ^ Fintype.card K =
      (∏ z, mass v a z) * t ^ (Fintype.card (Plane w) * (Fintype.card K - 1)) ↔
        target w v a = t := by
  have hn : Nonempty (Plane w) := ⟨⟨0, map_zero w⟩⟩
  have hq : 1 < Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have he : 0 < Fintype.card (Plane w) * (Fintype.card K - 1) :=
    Nat.mul_pos Fintype.card_pos (by omega)
  rw [product_identity hw]
  exact ⟨fun h => Nat.pow_left_injective he.ne' (Nat.eq_of_mul_eq_mul_left hpos h),
    fun h => by rw [h]⟩

variable {J : Type*} [Fintype J]

/-- A coordinate label acting by the dot product. -/
def form (b : J → K) : (J → K) →ₗ[K] K where
  toFun z := ∑ j, b j * z j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

omit [Fintype K] [DecidableEq K] in
theorem form_injective : Function.Injective (form (J := J) (K := K)) := by
  classical
  intro x y h
  funext j
  have e := DFunLike.congr_fun h (Pi.single j 1)
  simpa [form, Pi.single_apply] using e

omit [Fintype K] [DecidableEq K] in
theorem form_nonzero {b : J → K} (hb : b ≠ 0) : form b ≠ 0 := by
  intro h
  apply hb
  apply form_injective
  rw [h]
  ext
  simp [form]

omit [Fintype K] [DecidableEq K] in
theorem label_criterion (b d : J → K) :
    OnLine (form b) (form d) ↔ ∃ c : K, c ≠ 0 ∧ d = c • b := by
  have h (c : K) : form (c • b) = c • form b := by
    ext
    simp [form, Finset.mul_sum, mul_assoc]
  simp only [OnLine, ← h, form_injective.eq_iff]

/-- The exact exponent in the notebook, in dimension k + 1. -/
theorem coordinate_identity {k : ℕ} {b : Fin (k+1) → K} (hb : b ≠ 0)
    (d : I → Fin (k+1) → K) (a : I → M) :
    (∏ z : Plane (form b), mass (fun i => form (d i)) a z.val) ^ Fintype.card K =
      (∏ z, mass (fun i => form (d i)) a z) *
      (∏ i, if ∃ c : K, c ≠ 0 ∧ d i = c • b then a i else 1) ^
        (Fintype.card K ^ k * (Fintype.card K - 1)) := by
  rw [product_identity (form_nonzero hb), coordinate_size (form_nonzero hb)]
  simp only [target, selected, label_criterion]

end

assert_kernel_only chart
assert_kernel_only transverse
assert_kernel_only plane_size
assert_kernel_only coordinate_size
assert_kernel_only prod_invariant
assert_kernel_only prod_off_line
assert_kernel_only sum_invariant
assert_kernel_only sum_off_line
assert_kernel_only sum_missing
assert_kernel_only full_prod
assert_kernel_only row_identity
assert_kernel_only product_identity
assert_kernel_only unique_target
assert_kernel_only form_injective
assert_kernel_only form_nonzero
assert_kernel_only label_criterion
assert_kernel_only coordinate_identity

end ArithmeticReconstruction
