import TetraStereo.Combinatorics.ArithmeticContrast
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Arithmetic means and directional contrasts

Weights can be arbitrary real numbers. In particular take a prime power's bit
weight, or use the logarithm of the product selected by each test.
-/

namespace ArithmeticReconstruction

open scoped Classical
noncomputable section

variable {K E I : Type*} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup E] [Module K E] [Fintype E] [Fintype I]

/-- The difference of the two averages, including the zero test in each. -/
def contrast (w : E →ₗ[K] K) (f : E → ℝ) : ℝ :=
  (∑ z : Plane w, f z.val) / (Fintype.card (Plane w) : ℝ) -
  (∑ z, f z) / (Fintype.card E : ℝ)

omit [Fintype K] in
theorem contrast_add (w : E →ₗ[K] K) (f g : E → ℝ) :
    contrast w (fun z => f z + g z) = contrast w f + contrast w g := by
  simp only [contrast, Finset.sum_add_distrib, add_div]
  ring

omit [Fintype K] in
theorem contrast_sum (w : E →ₗ[K] K) (g : I → E → ℝ) :
    contrast w (fun z => ∑ i, g i z) = ∑ i, contrast w (g i) := by
  unfold contrast
  simp only [div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset E))]
  simp only [Finset.sum_mul, Finset.sum_sub_distrib]

theorem contrast_scale {w : E →ₗ[K] K} (hw : w ≠ 0) (f : E → ℝ) :
    contrast w f * (Fintype.card (Plane w) : ℝ) * (Fintype.card K : ℝ) =
      (Fintype.card K : ℝ) * (∑ z : Plane w, f z.val) - ∑ z, f z := by
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hn : Nonempty (Plane w) := ⟨⟨0, map_zero w⟩⟩
  have hm : (Fintype.card (Plane w) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [contrast, ← plane_size hw, Nat.cast_mul]
  field_simp

theorem contrast_zero {w : E →ₗ[K] K} (hw : w ≠ 0) (f : E → ℝ)
    (hf : Fintype.card K • (∑ z : Plane w, f z.val) = ∑ z, f z) :
    contrast w f = 0 := by
  have hn : Nonempty (Plane w) := ⟨⟨0, map_zero w⟩⟩
  have eq := contrast_scale hw f
  rw [nsmul_eq_mul] at hf
  rw [hf, sub_self] at eq
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hm : (Fintype.card (Plane w) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hq)).resolve_right hm

theorem off_line_zero {w v : E →ₗ[K] K} (hw : w ≠ 0) (h : ¬ OnLine w v)
    (f : K → ℝ) : contrast w (fun x => f (v x)) = 0 :=
  contrast_zero hw _ (sum_off_line hw h f)

def score (v : I → E →ₗ[K] K) (a : I → ℝ) (z : E) : ℝ :=
  ∑ i, if v i z = 0 then a i else 0

def lineWeight (w : E →ₗ[K] K) (v : I → E →ₗ[K] K) (a : I → ℝ) : ℝ :=
  ∑ i, if OnLine w (v i) then a i else 0

theorem weighted_identity {w : E →ₗ[K] K} (hw : w ≠ 0)
    (v : I → E →ₗ[K] K) (a : I → ℝ) :
    contrast w (score v a) =
      (1 - 1 / (Fintype.card K : ℝ)) * lineWeight w v a := by
  have eq := congrArg Multiplicative.toAdd
    (product_identity hw v (fun i => Multiplicative.ofAdd (a i)))
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hn : Nonempty (Plane w) := ⟨⟨0, map_zero w⟩⟩
  have hm : (Fintype.card (Plane w) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [mass, row, target, selected, apply_ite Multiplicative.toAdd, nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ Fintype.card K from Fintype.card_pos)] at eq
  apply mul_right_cancel₀ hq
  apply mul_right_cancel₀ hm
  rw [mul_right_comm _ (Fintype.card K : ℝ), contrast_scale hw]
  unfold score lineWeight
  rw [eq]
  field_simp
  ring

omit [Fintype E] [Fintype K] in
/-- The log of the grouped product is a test-weighted sum. -/
theorem log_mass (v : I → E →ₗ[K] K) (a : I → ℕ) (ha : ∀ i, 0 < a i) (z : E) :
    Real.log ((mass v a z : ℕ) : ℝ) = score v (fun i => Real.log (a i : ℝ)) z := by
  rw [mass, Nat.cast_prod, Real.log_prod]
  · unfold score
    apply Fintype.sum_congr
    intro i
    by_cases h : v i z = 0 <;> simp [row, h]
  · intro i _
    by_cases h : v i z = 0 <;> simp [row, h, (ha i).ne']

omit [Fintype E] [Fintype K] [DecidableEq K] in
theorem log_target (w : E →ₗ[K] K) (v : I → E →ₗ[K] K) (a : I → ℕ) (ha : ∀ i, 0 < a i) :
    Real.log ((target w v a : ℕ) : ℝ) = lineWeight w v (fun i => Real.log (a i : ℝ)) := by
  rw [target, Nat.cast_prod, Real.log_prod]
  · unfold lineWeight
    apply Fintype.sum_congr
    intro i
    by_cases h : OnLine w (v i) <;> simp [selected, h]
  · intro i _
    by_cases h : OnLine w (v i) <;> simp [selected, h, (ha i).ne']

/-- The mean difference in natural logarithms. -/
theorem log_contrast {w : E →ₗ[K] K} (hw : w ≠ 0)
    (v : I → E →ₗ[K] K) (a : I → ℕ) (ha : ∀ i, 0 < a i) :
    contrast w (fun z => Real.log ((mass v a z : ℕ) : ℝ)) =
      (1 - 1 / (Fintype.card K : ℝ)) * Real.log ((target w v a : ℕ) : ℝ) := by
  simp only [log_mass v a ha, log_target w v a ha, weighted_identity hw]

/-- The notebook uses base two. -/
theorem bit_contrast {w : E →ₗ[K] K} (hw : w ≠ 0)
    (v : I → E →ₗ[K] K) (a : I → ℕ) (ha : ∀ i, 0 < a i) :
    contrast w (fun z => Real.log ((mass v a z : ℕ) : ℝ) / Real.log 2) =
      (1 - 1 / (Fintype.card K : ℝ)) * (Real.log ((target w v a : ℕ) : ℝ) / Real.log 2) := by
  have h := congrArg (fun r : ℝ => r * (Real.log 2)⁻¹) (log_contrast hw v a ha)
  simp only [contrast, div_eq_mul_inv, ← Finset.sum_mul] at h ⊢
  linear_combination h

omit [Fintype K] [Fintype E] in
/-- Each power of a prime gives the same zero test until the characteristic
is reached. A separate power index is essential here. -/
theorem power_score {p : ℕ} [CharP K p] (v : I → E →ₗ[K] K)
    (e : I → ℕ) (he : ∀ i, e i < p) (a : I → ℝ) (z : E) :
    (∑ i, ∑ j ∈ Finset.range (e i),
      if ((j + 1 : ℕ) : K) * v i z = 0 then a i else 0) =
    score v (fun i => e i * a i) z := by
  apply Fintype.sum_congr
  intro i
  have eq : ∀ j ∈ Finset.range (e i),
      (if ((j + 1 : ℕ) : K) * v i z = 0 then a i else 0) =
        if v i z = 0 then a i else 0 := by
    intro j hj
    have hn : ((j+1 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (lt_of_le_of_lt
        (Finset.mem_range.mp hj) (he i))
    simp only [mul_eq_zero, hn, false_or]
  rw [Finset.sum_congr rfl eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  split <;> simp

/-- The one-third test of note 194. The constant a is unknown to the decision
rule. A genuine candidate must attain the high band. -/
theorem third_test {D : Type*} (s : D → ℝ) (truth : D → Prop)
    (a : ℝ) (ha : 0 < a) (top : D) (htop : ∀ d, s d ≤ s top)
    (hit : ∃ d, truth d) (high : ∀ d, truth d → 3*a/4 ≤ s d ∧ s d ≤ 17*a/8)
    (low : ∀ d, ¬ truth d → s d ≤ a/4) (d : D) :
    s top / 3 < s d ↔ truth d := by
  obtain ⟨u, hu⟩ := hit
  have hub : s top ≤ 17*a/8 := by
    by_cases ht : truth top
    · exact (high top ht).2
    · linarith [low top ht]
  constructor
  · intro h
    by_contra hfalse
    linarith [(high u hu).1, htop u, low d hfalse]
  · intro hd
    linarith [(high d hd).1]

end

assert_kernel_only contrast_add
assert_kernel_only contrast_sum
assert_kernel_only contrast_scale
assert_kernel_only contrast_zero
assert_kernel_only off_line_zero
assert_kernel_only weighted_identity
assert_kernel_only log_mass
assert_kernel_only log_target
assert_kernel_only log_contrast
assert_kernel_only bit_contrast
assert_kernel_only power_score
assert_kernel_only third_test

end ArithmeticReconstruction
