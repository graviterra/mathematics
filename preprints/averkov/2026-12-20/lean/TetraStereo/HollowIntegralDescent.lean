import TetraStereo.HollowIntegralTail

/-!
# From the tail to the rank-four contradiction

The loss budget is proved without a square root. At rank five the single
torus test T=12, j=11 already suffices.
-/

namespace Hollow.Integral.Tail

variable {d : ℕ} {V J μ : ℕ → ℝ} (h : Tail d V J μ)
include h

theorem loss_six (le : 6 ≤ d) (large : 75 < V 4) : 1 / J 6 < V 4 / 500000 := by
  have a : V 5 ≤ J 5 * V 4 := h.volume 5 le_rfl (by omega)
  have b : V 6 ≤ J 6 * V 5 := h.volume 6 (by decide) le
  have l : J 5 ≤ 2*J 6 := h.length 6 (by decide) le
  have p := h.pos 6 (by decide) le
  have y : 0 < V 4 := by linarith
  have vol : 7000000000 < (J 6)^2 * V 4 := by
    linarith only [h.size_six le,b,mul_le_mul_of_nonneg_left a p.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l y.le) p.le]
  rw [div_lt_div_iff₀ p (by norm_num)]
  by_contra! e
  linarith only [mul_lt_mul_of_pos_right vol y,large,
    pow_le_pow_left₀ (mul_nonneg y.le p.le) e 2]

theorem loss_four (le : 5 ≤ d) (large : 75 < V 4) :
    1-μ 4 < 2/1000 + V 4/25000 := by
  have p := h.pos 5 le_rfl le
  have v : V 5 ≤ J 5 * V 4 := h.volume 5 le_rfl le
  have a : 1/J 5 < V 4/27000 := by
    rw [div_lt_div_iff₀ p (by norm_num)]
    linarith only [v,h.size_five le]
  have b : μ 5 ≤ μ 4 + 1/J 5 := h.drop 5 le_rfl le
  rcases eq_or_lt_of_le le with e | lt
  · have q : 1 ≤ μ 5 := e.symm ▸ h.hollow
    linarith only [large,a,b,q]
  have c : μ 6 ≤ μ 5 + 1/J 6 := h.drop 6 (by decide) lt
  have t := h.tail_loss 0 lt
  norm_num [scale] at t
  linarith only [large,a,b,c,t,h.loss_six lt large]

theorem radius_four (le : 5 ≤ d) (large : 75 < V 4)
    (w : Window (V 4) (J 4) (μ 4) (μ 3) (V 3)) : 99/100 < μ 4 := by
  have b : μ 5 ≤ μ 4 + 1/J 5 := h.drop 5 le_rfl le
  have m := h.mu_five le
  have q : 89/100 < μ 4 := by
    linarith only [b,m,one_div_lt_one_div_of_lt (by norm_num) (h.j_five le)]
  have l : J 4 ≤ 64 := by
    by_contra! e
    have t : J 4 ≤ 2*J 5 := h.length 5 le_rfl le
    have s : 32 < J 5 := by linarith only [e,t]
    linarith only [b,m,w.radius,w.ceiling,one_div_lt_one_div_of_lt (by norm_num) s,
      one_div_lt_one_div_of_lt (by norm_num) e]
  exact w.feedback q l (h.loss_four le large)

theorem descent (le : 5 ≤ d) (large : 75 < V 4)
    (w : Window (V 4) (J 4) (μ 4) (μ 3) (V 3))
    (ch : 99/100 < μ 4 → Chord4 ((99/100)^4 * V 4)) : False :=
  (h.radius_four le large w).not_ge (projection_four ch (by linarith only [large]))

end Hollow.Integral.Tail

assert_kernel_only Hollow.Integral.Tail.loss_six
assert_kernel_only Hollow.Integral.Tail.loss_four
assert_kernel_only Hollow.Integral.Tail.radius_four
assert_kernel_only Hollow.Integral.Tail.descent
#print axioms Hollow.Integral.Tail.descent
