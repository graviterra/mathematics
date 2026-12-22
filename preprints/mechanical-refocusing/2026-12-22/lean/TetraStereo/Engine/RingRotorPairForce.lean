import TetraStereo.KernelOnly
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial range for a Lennard-Jones pair

Use relative displacement, reduced mass m, separation r and x = r / σ.
The signed radius of 2q + (h²/2) a(q), in units of σ, is radial A x with
A = 12 ε h² / (m σ²). For 0 < A ≤ 1 its image is a closed half-line with
positive minimum. There is exactly one critical radius on the physical domain.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace TetraStereo.Engine.RingSaddle.PairForce

def energy (ε σ r : ℝ) : ℝ := 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)
def force (ε σ r : ℝ) : ℝ := 24 * ε / r * (2 * (σ / r) ^ 12 - (σ / r) ^ 6)
def strength (ε σ h m : ℝ) : ℝ := 12 * ε * h ^ 2 / (m * σ ^ 2)
def radial (A x : ℝ) : ℝ := 2 * x + A * (2 - x ^ 6) / x ^ 13
def slope (A x : ℝ) : ℝ := 2 * x ^ 14 + 7 * A * x ^ 6 - 26 * A

theorem energy_deriv (ε σ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (energy ε σ) (-force ε σ r) r := by
  have du := (hasDerivAt_const r σ).fun_div (hasDerivAt_id' r) hr.ne'
  convert ((du.fun_pow 12).sub (du.fun_pow 6)).const_mul (4 * ε) using 1
  norm_num [force]
  field_simp
  ring

theorem physical_radius (ε h : ℝ) {σ m r : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hr : 0 < r) :
    2 * r + h ^ 2 / 2 * (force ε σ r / m) =
      σ * radial (strength ε σ h m) (r / σ) := by
  unfold force radial strength
  field_simp
  ring

variable {A x c : ℝ}

theorem radius_lower (ha : 0 < A) (hb : A ≤ 1) (hx : 0 < x) : x ≤ radial A x := by
  have aux : A * x ^ 6 ≤ x ^ 14 + 2 * A := by
    rcases le_total x 1 with h | h
    · have hp : x ^ 6 ≤ 1 := pow_le_one₀ hx.le h
      nlinarith only [ha, pow_pos hx 14, mul_le_mul_of_nonneg_left hp ha.le]
    · have hp : x ^ 6 ≤ x ^ 14 := pow_le_pow_right₀ h (by decide)
      nlinarith only [ha, hp, mul_le_mul_of_nonneg_right hb (pow_pos hx 6).le]
  have low : -x ≤ A * (2 - x ^ 6) / x ^ 13 := by
    apply (le_div_iff₀ (pow_pos hx 13)).mpr
    nlinarith only [aux]
  unfold radial
  linarith only [low]

theorem ratio_lower (ha : 0 < A) (hb : A ≤ 1) (hx : 0 < x) : 1 ≤ radial A x / x := by
  rw [le_div_iff₀ hx, one_mul]
  exact radius_lower ha hb hx

theorem small_radius (ha : 0 < A) (hx : 0 < x) (h : x ≤ 1) : A / x ≤ radial A x := by
  have hp : x ^ 6 ≤ 1 := pow_le_one₀ hx.le h
  calc
    A / x ≤ A / x ^ 13 := div_le_div_of_nonneg_left ha.le (pow_pos hx 13)
      (pow_le_of_le_one hx.le h (by decide))
    _ ≤ A * (2 - x ^ 6) / x ^ 13 := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right ha.le (by linarith only [hp])) (pow_pos hx 13).le
    _ ≤ radial A x := le_add_of_nonneg_left (by positivity : 0 ≤ 2 * x)

theorem at_collision (ha : 0 < A) : Tendsto (radial A) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro y
  have hp : 0 < max y 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos ha hp)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx h h1
  have px : 0 < x := hx
  have hmul := (lt_div_iff₀ hp).mp (show x < A / max y 1 from h)
  refine (le_max_left y 1).trans (le_trans ?_ (small_radius ha px (le_of_lt h1)))
  apply (le_div_iff₀ px).mpr
  exact (mul_comm _ _).le.trans hmul.le

theorem at_infinity (ha : 0 < A) (hb : A ≤ 1) : Tendsto (radial A) atTop atTop := by
  apply tendsto_atTop.mpr
  intro y
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop y] with x hx hy
  exact hy.trans (radius_lower ha hb hx)

theorem radial_deriv (A : ℝ) (hx : 0 < x) :
    HasDerivAt (radial A) (slope A x / x ^ 14) x := by
  have d := hasDerivAt_id' x
  have dn := ((d.fun_pow 6).const_sub 2).const_mul A
  convert (d.const_mul 2).add (dn.fun_div (d.fun_pow 13) (pow_pos hx 13).ne') using 1
  norm_num [slope]
  field_simp
  ring

theorem radial_cont (A : ℝ) : ContinuousOn (radial A) (Ioi 0) :=
  fun _ hx => (radial_deriv A hx).continuousAt.continuousWithinAt

theorem slope_strict (ha : 0 < A) : StrictMonoOn (slope A) (Ici 0) := by
  intro x hx y _ h
  have h₁ : x ^ 14 < y ^ 14 := pow_lt_pow_left₀ h hx (by decide)
  have h₂ : x ^ 6 < y ^ 6 := pow_lt_pow_left₀ h hx (by decide)
  unfold slope
  nlinarith only [h₁, mul_lt_mul_of_pos_left h₂ ha]

theorem critical_exists (ha : 0 < A) : ∃ c > 0, slope A c = 0 := by
  have h0 : slope A 0 < 0 := by norm_num [slope]; linarith
  have h2 : 0 < slope A 2 := by norm_num [slope]; linarith
  have ct : Continuous (slope A) := by unfold slope; fun_prop
  obtain ⟨c, hc, eq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num) ct.continuousOn
    (show (0 : ℝ) ∈ Icc (slope A 0) (slope A 2) from ⟨h0.le, h2.le⟩)
  have pc : 0 < c := by
    rcases hc.1.eq_or_lt with h | h
    · rw [← h] at eq
      exact (h0.ne eq).elim
    · exact h
  exact ⟨c, pc, eq⟩

theorem only_critical (ha : 0 < A) (hc : 0 < c) (eq : slope A c = 0) (hx : 0 < x) :
    deriv (radial A) x = 0 ↔ x = c := by
  rw [(radial_deriv A hx).deriv, div_eq_zero_iff, or_iff_left (pow_pos hx 14).ne']
  exact ⟨fun h => (slope_strict ha).injOn hx.le hc.le (h.trans eq.symm), fun h => h ▸ eq⟩

theorem branches (ha : 0 < A) (hc : 0 < c) (eq : slope A c = 0) :
    StrictAntiOn (radial A) (Ioc 0 c) ∧ StrictMonoOn (radial A) (Ici c) := by
  constructor
  · refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      ((radial_cont A).mono fun _ h => h.1) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [(radial_deriv A hx.1).deriv]
    exact div_neg_of_neg_of_pos ((slope_strict ha hx.1.le hc.le hx.2).trans_eq eq)
      (pow_pos hx.1 14)
  · refine strictMonoOn_of_deriv_pos (convex_Ici _)
      ((radial_cont A).mono fun _ h => hc.trans_le h) ?_
    intro x hx
    rw [interior_Ici] at hx
    have px : 0 < x := hc.trans hx
    rw [(radial_deriv A px).deriv]
    have hp : slope A c < slope A x := slope_strict ha hc.le px.le hx
    rw [eq] at hp
    exact div_pos hp (pow_pos px 14)

theorem radius_image (ha : 0 < A) (hb : A ≤ 1) (hc : 0 < c) (eq : slope A c = 0) :
    radial A '' Ioi 0 = Ici (radial A c) := by
  obtain ⟨left, right⟩ := branches ha hc eq
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases le_total x c with h | h
    · exact left.antitoneOn ⟨hx, h⟩ ⟨hc, le_rfl⟩ h
    · exact right.monotoneOn (self_mem_Ici (a := c)) (mem_Ici.mpr h) h
  · intro hy
    have cy : c ≤ y := (radius_lower ha hb hc).trans hy
    have py := hc.trans_le cy
    have ct : ContinuousOn (radial A) (Icc c y) :=
      (radial_cont A).mono fun _ h => hc.trans_le h.1
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc cy ct
      (show y ∈ Icc (radial A c) (radial A y) from ⟨hy, radius_lower ha hb py⟩)
    exact ⟨x, hc.trans_le hx.1, e⟩

theorem positive_half_line (ha : 0 < A) (hb : A ≤ 1) :
    ∃ d > 0, radial A '' Ioi 0 = Ici d := by
  obtain ⟨c, hc, eq⟩ := critical_exists ha
  exact ⟨radial A c, hc.trans_le (radius_lower ha hb hc), radius_image ha hb hc eq⟩

assert_kernel_only energy_deriv
assert_kernel_only physical_radius
assert_kernel_only radius_lower
assert_kernel_only ratio_lower
assert_kernel_only small_radius
assert_kernel_only at_collision
assert_kernel_only at_infinity
assert_kernel_only radial_deriv
assert_kernel_only radial_cont
assert_kernel_only slope_strict
assert_kernel_only critical_exists
assert_kernel_only only_critical
assert_kernel_only branches
assert_kernel_only radius_image
assert_kernel_only positive_half_line

end TetraStereo.Engine.RingSaddle.PairForce
