import TetraStereo.Combinatorics.PhaseLift

/-!
# An explicit exclusion radius for the finite character argument

A lower bound on all barycentric weights also works as a chordal
exclusion radius. We only need a weak form of the sine inequality.
-/

namespace Zakharov.Short
open Finset PhaseLift EmptySimplexPacking
open scoped Real

private theorem half_angle {x : ℝ} (h : 0 ≤ x) (u : x ≤ π / 2) :
    x ≤ 4 * Real.sin x := by
  let y := x / 2
  have hy : 0 ≤ y := by unfold y; linarith
  have hu : y ≤ 1 := by unfold y; linarith [Real.pi_le_four]
  have hsin : y / 2 ≤ Real.sin y := by
    have ht := (abs_le.mp (Real.sin_bound (show |y| ≤ 1 by rwa [abs_of_nonneg hy]))).1
    rw [abs_of_nonneg hy] at ht
    have h3 := pow_le_pow_of_le_one hy hu (show 1 ≤ (3:ℕ) by decide)
    have h4 := pow_le_pow_of_le_one hy hu (show 1 ≤ (4:ℕ) by decide)
    linarith
  have hcos : 1 / 2 ≤ Real.cos y := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hy (by linarith [Real.pi_pos])
      (by unfold y; linarith [Real.pi_pos])
  have he : Real.sin x = 2 * Real.sin y * Real.cos y := by
    rw [← Real.sin_two_mul, show 2*y = x by unfold y; ring]
  rw [he]
  have hm := mul_le_mul hsin hcos (by norm_num) (by linarith)
  linarith [show x = 2*y by unfold y; ring]

private theorem chord_small {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    x ≤ 2 * Real.sin (π*x) := by
  have h := half_angle (mul_nonneg Real.pi_pos.le lo)
    (by nlinarith [Real.pi_pos] : π*x ≤ π/2)
  nlinarith [Real.two_le_pi]

theorem chord {u t δ : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hl : δ ≤ t) (hr : t ≤ 1 - δ)
    (hne : ‖Complex.exp (2 * (π : ℂ) * Complex.I * u) /
      Complex.exp (2 * (π : ℂ) * Complex.I * t) - 1‖ < δ) :
    |u-t| < δ := by
  rw [← Complex.exp_sub, show 2 * (π:ℂ) * Complex.I * u - 2 * (π:ℂ) * Complex.I * t =
    Complex.I * ((2*π*(u-t):ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * (u-t) / 2 = π * (u-t) by ring] at hne
  have he : 2 * Real.sin (π * |u-t|) < δ := by
    rcases le_total 0 (u-t) with h|h
    · rw [abs_of_nonneg h]
      exact (le_abs_self _).trans_lt hne
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, mul_neg]
      exact (neg_le_abs _).trans_lt hne
  rcases le_total |u-t| (1/2) with ha|ha
  · exact (chord_small (abs_nonneg _) ha).trans_lt he
  have hm : |u-t| ≤ 1-δ := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hd : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hne
  have hw := chord_small (x := 1 - |u-t|) (by linarith) (by linarith)
  rw [mul_sub, mul_one, Real.sin_pi_sub] at hw
  linarith

variable {ι : Type} [Fintype ι] [Nontrivial ι] {p d : ℕ} [NeZero p]

theorem excludes {θ : ι → ℝ} {δ : ℝ} (hd : 0 < δ) (lo : ∀ i, δ ≤ θ i)
    (total : ∑ i, θ i = 1) {X : ι → Fin d → ZMod p} (hh : Hollow p X) (g : H X) :
    ¬ ∀ i, ‖phase X g i / Complex.exp (2 * (π : ℂ) * Complex.I * (θ i : ℂ)) - 1‖ < δ := by
  classical
  intro near
  have both (i : ι) : -θ i < ((g.val i).val : ℝ) / p - θ i ∧
      ((g.val i).val : ℝ) / p - θ i < θ i := by
    obtain ⟨j,hj⟩ := exists_ne i
    have hsum : θ i + θ j ≤ 1 := by
      rw [← total, ← sum_pair hj.symm]
      exact sum_le_univ_sum_of_nonneg (fun k => hd.le.trans (lo k))
    apply abs_lt.mp
    apply lt_of_lt_of_le _ (lo i)
    apply chord _ (lo i) (by linarith [lo j])
    · rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, ← mul_div_assoc]
      exact near i
    · have hp := NeZero.pos p
      refine ⟨by positivity,?_⟩
      rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (ZMod.val_lt _).le
  have am (i : ι) : 0 < (g.val i).val := by
    have h : 0 < ((g.val i).val : ℝ) / p := by linarith [(both i).1]
    by_contra! h0
    simp [show (g.val i).val = 0 by omega] at h
  have hi : ∑ i, ((g.val i).val : ℝ) / p < 2 := by
    calc
      _ < ∑ i, 2 * θ i := sum_lt_sum_of_nonempty univ_nonempty
        (fun i _ => by linarith [(both i).2])
      _ = _ := by rw [← mul_sum,total,mul_one]
  apply multiplicity hh _ am (mass (H_const X g) am hi)
  ext j
  simp only [sum_apply, Pi.smul_apply, Pi.zero_apply]
  simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]
  exact H_coord X g j

assert_kernel_only chord
assert_kernel_only excludes
end Zakharov.Short
