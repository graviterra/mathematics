import TetraStereo.Combinatorics.ArithmeticMeans
import TetraStereo.Combinatorics.UniversalGaugeProbe
import TetraStereo.Combinatorics.ArithmeticInverse
import Mathlib.Tactic.NormNum

/-!
# What a product of isolated ring measurements determines

We use Family 018's trace rule as an explicit hypothesis, with one independent
word per label. A product of paired counts is geometric in the hit count.
The individual readings need not be available to the decoder.
-/

namespace ArithmeticReconstruction.Gauge
open TetraStereo.Combinatorics.UniversalStereo.Gauge.Probe
open scoped Classical

variable {count : Bits → Bits → ℕ}

/-- One binary digit of the count reports whether the selected edge agrees. -/
theorem edge_bit (law : TraceLaw count) (x : Bits) (i : Index) :
    count x (toggle x (probe i)) / 2^32 % 2 = 1 ↔ x i = x (i+1) := by
  rw [probe_value law]
  by_cases h : x i = x (i+1) <;> simp [h]

variable {K E I : Type*} [Field K] [DecidableEq K] [AddCommGroup E] [Module K E]

/-- The first edge has equal endpoints exactly when the input vanishes. -/
def encode (r : K) : Bits := fun i => if i = 1 then decide (r ≠ 0) else false

def isolated (count : Bits → Bits → ℕ) (r : K) : ℕ :=
  count (encode r) (toggle (encode r) (probe 0))

theorem isolated_eq (law : TraceLaw count) (r : K) :
    isolated count r = 2^32 * (if r = 0 then 25 else 24) := by
  rw [isolated, probe_value law]
  by_cases h : r = 0 <;> simp [encode, h]

variable [Fintype I]

def pooled (count : Bits → Bits → ℕ) (v : I → E →ₗ[K] K) (z : E) : ℕ :=
  ∏ i, isolated count (v i z)

/-- The fixed baseline uses only the number of independent words. -/
def normalized (count : Bits → Bits → ℕ) (v : I → E →ₗ[K] K) (z : E) : ℚ :=
  (pooled count v z : ℚ) / (2^32 * 24 : ℚ) ^ Fintype.card I

theorem normalized_eq (law : TraceLaw count) (v : I → E →ₗ[K] K) (z : E) :
    normalized count v z = mass v (fun _ => (25/24 : ℚ)) z := by
  rw [normalized, pooled, Nat.cast_prod]
  have hc : (2^32 * 24 : ℚ) ^ Fintype.card I = ∏ _ : I, (2^32 * 24 : ℚ) := by simp
  rw [hc, ← Finset.prod_div_distrib]
  unfold mass
  apply Fintype.prod_congr
  intro i
  rw [isolated_eq law]
  by_cases h : v i z = 0 <;> norm_num [h, row]

noncomputable section

omit [DecidableEq K] in
def multiplicity (w : E →ₗ[K] K) (v : I → E →ₗ[K] K) : ℕ :=
  (Finset.univ.filter fun i => OnLine w (v i)).card

omit [DecidableEq K] in
theorem target_power (w : E →ₗ[K] K) (v : I → E →ₗ[K] K) :
    target w v (fun _ => (25/24 : ℚ)) = (25/24 : ℚ) ^ multiplicity w v := by
  unfold target selected multiplicity
  rw [← Finset.prod_filter, Finset.prod_const]

variable [Fintype K] [Fintype E]

/-- The product identity for the observed counts. It holds even with collisions. -/
theorem pooled_identity (law : TraceLaw count) {w : E →ₗ[K] K} (hw : w ≠ 0)
    (v : I → E →ₗ[K] K) :
    (∏ z : Plane w, normalized count v z.val) ^ Fintype.card K =
      (∏ z, normalized count v z) * (25/24 : ℚ) ^
        (multiplicity w v * (Fintype.card (Plane w) * (Fintype.card K - 1))) := by
  simp only [normalized_eq law, product_identity hw, target_power, pow_mul]

/-- A candidate integer passes exactly when it counts the nonzero labels
on the chosen line. The left side can be evaluated from pooled counts alone. -/
theorem histogram_test (law : TraceLaw count) {w : E →ₗ[K] K} (hw : w ≠ 0)
    (v : I → E →ₗ[K] K) (m : ℕ) :
    (∏ z : Plane w, normalized count v z.val) ^ Fintype.card K =
      (∏ z, normalized count v z) * (25/24 : ℚ) ^
        (m * (Fintype.card (Plane w) * (Fintype.card K - 1))) ↔
      multiplicity w v = m := by
  have hn : Nonempty (Plane w) := ⟨⟨0, map_zero w⟩⟩
  have hq : 1 < Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have he : 0 < Fintype.card (Plane w) * (Fintype.card K - 1) :=
    Nat.mul_pos Fintype.card_pos (by omega)
  have hp : 0 < ∏ z, normalized count v z := by
    apply Finset.prod_pos
    intro z _
    rw [normalized_eq law, mass]
    apply Finset.prod_pos
    intro i _
    unfold row
    split <;> norm_num
  rw [pooled_identity law hw]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_right he
    apply (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 25/24)).injective
    exact mul_left_cancel₀ hp.ne' h
  · intro h
    rw [h]

/-- With a fixed number of words, equality of every pooled observation
is equivalent to equality of the entire nonzero projective histogram. -/
theorem pooled_iff (law : TraceLaw count) (v u : I → E →ₗ[K] K) :
    pooled count v = pooled count u ↔
    ∀ w : E →ₗ[K] K, w ≠ 0 → multiplicity w v = multiplicity w u := by
  constructor
  · intro same w hw
    apply (histogram_test law hw v _).mp
    have h : normalized count v = normalized count u := by
      funext z
      simp only [normalized, same]
    rw [h, pooled_identity law hw]
  · intro same
    funext z
    let a : I → ℚ := fun _ => 25/24
    have eq : (∏ w ∈ selectors z, target w v a) = ∏ w ∈ selectors z, target w u a := by
      apply Finset.prod_congr rfl
      intro w hw
      simp only [a, target_power, same w (selector_ne hw)]
    have hp : (∏ w ∈ selectors z, target w u a) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro w _
      rw [show a = fun _ => (25/24 : ℚ) from rfl, target_power]
      exact pow_ne_zero _ (by norm_num)
    have h : mass v a z = mass u a z := by
      apply mul_right_cancel₀ hp
      rw [reconstruct u, ← eq, reconstruct]
    have hn : normalized count v z = normalized count u z := by
      simpa only [normalized_eq law] using h
    unfold normalized at hn
    have hd : ((2:ℚ)^32 * 24) ^ Fintype.card I ≠ 0 := pow_ne_zero _ (by norm_num)
    exact Nat.cast_injective (R := ℚ) ((div_left_inj' hd).mp hn)

end

assert_kernel_only pooled_iff
assert_kernel_only edge_bit
assert_kernel_only isolated_eq
assert_kernel_only normalized_eq
assert_kernel_only target_power
assert_kernel_only pooled_identity
assert_kernel_only histogram_test

end ArithmeticReconstruction.Gauge
