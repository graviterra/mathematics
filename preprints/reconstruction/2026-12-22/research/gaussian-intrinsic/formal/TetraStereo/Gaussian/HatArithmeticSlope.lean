import TetraStereo.Gaussian.HatArithmeticGrid

/-!
# Graviterra — an additive system of nonnegative real exponents

The rational-linear section has eventually integral values on each
argument. Restrict to nonnegative slopes and use natural exponents. Any
fixed additive identity holds exactly at all sufficiently large stages.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Grid

open Filter
open scoped Topology

def coefficients : ℝ →ₗ[ℚ] (ℕ → ℝ) :=
  (LinearMap.snd ℚ ℝ (ℕ → ℝ)).comp (compatible.subtype.comp split.choose)

theorem normalized (r : ℝ) :
    Tendsto (fun n => coefficients r n / n) atTop (𝓝 r) := by
  have he : (split.choose r).val.1 = r := LinearMap.congr_fun split.choose_spec r
  have ht := (split.choose r).property.1
  rw [he] at ht
  exact ht

theorem whole (r : ℝ) : ∀ᶠ n in atTop, ∃ z : ℤ, coefficients r n = z := by
  filter_upwards [(split.choose r).property.2 1] with n hn
  obtain ⟨z,hz⟩ := hn
  rw [Rat.cast_one,one_mul] at hz
  exact ⟨z,hz⟩

def exponent (r : ℝ) (n : ℕ) := ⌊coefficients r n⌋.toNat

lemma exponent_zero : exponent 0 = 0 := by
  funext n
  simp [exponent]

lemma eventually_exact {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ n in atTop, (exponent r n:ℝ) = coefficients r n := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [exponent_zero]
  filter_upwards [whole r, (normalized r).eventually (lt_mem_nhds h),
    eventually_gt_atTop 0] with n hn ht hp
  obtain ⟨z,hz⟩ := hn
  have ht' : (0:ℝ) < coefficients r n / n := ht
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hp),zero_mul] at ht'
  have hz' : 0 ≤ z := by exact_mod_cast ht'.le.trans_eq hz
  rw [exponent,hz,Int.floor_intCast,← Int.cast_natCast,Int.toNat_of_nonneg hz']

theorem exponent_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => (exponent r n:ℝ) / n) atTop (𝓝 r) := by
  apply (normalized r).congr'
  filter_upwards [eventually_exact hr] with n hn
  rw [hn]

theorem exponent_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∀ᶠ n in atTop, exponent (r+s) n = exponent r n + exponent s n := by
  filter_upwards [eventually_exact hr,eventually_exact hs,eventually_exact (add_nonneg hr hs)]
    with n h k e
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add,e,h,k,map_add,Pi.add_apply]

#print axioms normalized
#print axioms whole
#print axioms eventually_exact
#print axioms exponent_limit
#print axioms exponent_add

end Graviterra.Hat.Arithmetic.Grid
