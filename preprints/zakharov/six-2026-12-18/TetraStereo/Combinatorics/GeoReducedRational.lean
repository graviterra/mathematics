import TetraStereo.Combinatorics.GeoReducedWeights

/-!
# Positive rational averages in a reduced patch

Clearing a common denominator leaves the exact set of labels with
positive weight unchanged.
-/
namespace Zakharov.Family
open Finset
open scoped Classical
variable {n m : ℕ} {X : Configuration (Fin n) m} {q : Fin m → ℤ}

theorem clear_weights (θ : Fin n → ℚ) (nn : ∀ i, 0 ≤ θ i)
    (bal : ∀ j, ∑ i, θ i * ((X i j : ℚ) - q j) = 0) :
    ∃ a : Fin n → ℕ, (∀ i, 0 < a i ↔ 0 < θ i) ∧
      ∀ j, ∑ i, (a i : ℤ) * (X i j - q j) = 0 := by
  let D : ℕ := ∏ i, (θ i).den
  have hd : 0 < D := prod_pos (fun i _ => (θ i).den_pos)
  have hD : (0:ℚ) < D := by exact_mod_cast hd
  have den (i) : (θ i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
  choose r hr using den
  let b := fun i => (θ i).num * (r i : ℤ)
  have eq (i) : (b i : ℚ) = D * θ i := by
    have hd' : ((θ i).den : ℚ) ≠ 0 := by exact_mod_cast (θ i).den_ne_zero
    have he := (div_eq_iff hd').mp (θ i).num_div_den
    unfold b
    rw [Int.cast_mul,Int.cast_natCast,hr i,Nat.cast_mul,he]
    ring
  let a := fun i => (b i).toNat
  have np (i) : 0 ≤ b i := by
    have ep : (0:ℚ) ≤ b i := by rw [eq]; exact mul_nonneg hD.le (nn i)
    exact_mod_cast ep
  have h (i) : (a i : ℚ) = D * θ i := by
    rw [← eq,← Int.cast_natCast,Int.toNat_of_nonneg (np i)]
  refine ⟨a,fun i => ?_,fun j => ?_⟩
  · have e : (0:ℚ) < a i ↔ 0 < θ i := by rw [h,mul_pos_iff_of_pos_left hD]
    exact_mod_cast e
  · have e : ∑ i, (a i : ℚ) * ((X i j : ℚ) - q j) = 0 := by
      simp only [h,mul_assoc,←mul_sum,bal,mul_zero]
    exact_mod_cast e

theorem reduced_of_rational (θ : Fin n → ℚ) (nn : ∀ i, 0 ≤ θ i)
    (bal : ∀ j, ∑ i, θ i * ((X i j : ℚ) - q j) = 0)
    (occ : ∃ w, Centred X q w) (i : Fin n) (pos : 0 < θ i) : reduced X q i := by
  obtain ⟨a,h,ha⟩ := clear_weights θ nn bal
  exact reduced_of_weights a ha occ i ((h i).mpr pos)

theorem reduced_of_rational_present (θ : Fin n → ℚ) (nn : ∀ i, 0 ≤ θ i)
    (bal : ∀ j, ∑ i, θ i * ((X i j : ℚ) - q j) = 0)
    {a : Fin n} (ha : X a = q) (ne : ∃ b, 0 < θ b ∧ b ≠ a) :
    reduced X q a ∧ ∀ i, 0 < θ i → reduced X q i := by
  obtain ⟨v,h,hv⟩ := clear_weights θ nn bal
  obtain ⟨b,hb,ne⟩ := ne
  obtain ⟨h1,h2⟩ := reduced_of_present v hv ha ⟨b,(h b).mpr hb,ne⟩
  exact ⟨h1,fun i hi => h2 i ((h i).mpr hi)⟩

assert_kernel_only clear_weights
assert_kernel_only reduced_of_rational
assert_kernel_only reduced_of_rational_present
end Zakharov.Family
