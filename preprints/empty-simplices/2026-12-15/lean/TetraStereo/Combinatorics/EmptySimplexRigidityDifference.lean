import TetraStereo.Combinatorics.EmptySimplexUpperMoments

/-! A finite-difference proof of the four-term cancellation lemma. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper
variable {p : ℕ} [Fact p.Prime]

private def D (s : ZMod p) (f : ZMod p → ℤ) : ZMod p → ℤ := fun x ↦ f x - f (x-s)

private def dot (u : ZMod p) : ZMod p → ℤ := fun x ↦ if x = u then 1 else 0

private theorem D_comm (s t : ZMod p) (f : ZMod p → ℤ) :
    D s (D t f) = D t (D s f) := by
  funext x
  unfold D
  rw [sub_right_comm x s t]
  ring

private theorem D_add (s : ZMod p) (f g : ZMod p → ℤ) :
    D s (f+g) = D s f + D s g := by
  ext x
  simp only [D, Pi.add_apply]
  ring

private theorem D_dot (s u : ZMod p) (x : ZMod p) :
    dot u (x-s) = dot (u+s) x := by
  simp only [dot, sub_eq_iff_eq_add]

private theorem jump (x : ZMod p) :
    swing x - swing (x-1) = 2 - (p : ℤ) * (dot 0 x + dot 1 x) := by
  have one := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  by_cases h0 : x = 0
  · subst x
    have h1 : swing (-(1 : ZMod p)) = -swing (1 : ZMod p) := by
      simp [swing]
    rw [swing_zero, zero_sub, zero_sub, h1, swing_val _ one_ne_zero, one]
    simp [dot]
  by_cases h1 : x = 1
  · subst x
    rw [sub_self, swing_zero, swing_val _ one_ne_zero, one]
    simp [dot]
  have lt : 0 < x.val := ZMod.val_pos.mpr h0
  rw [swing_val x h0, swing_val _ (sub_ne_zero.mpr h1),
      ZMod.val_sub (by omega), one]
  simp only [dot, if_neg h0, if_neg h1]
  omega

private theorem D_swing (a : ZMod p) (ha : a ≠ 0) :
    D a⁻¹ (fun x ↦ swing (a*x)) = fun x ↦ 2 - (p : ℤ)*(dot 0 x + dot a⁻¹ x) := by
  funext x
  simp only [D, mul_sub, mul_inv_cancel₀ ha, jump, dot, mul_eq_zero,
    or_iff_right ha, (mul_eq_one_iff_inv_eq₀ (b := x) ha).trans eq_comm]

set_option maxHeartbeats 800000 in
private theorem delta_equation {a b c d : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ x, swing (a*x) + swing (b*x) + swing (c*x) + swing (d*x) = 0)
    (x : ZMod p) :
    2*dot 0 x + dot (b⁻¹+c⁻¹+d⁻¹) x + dot (a⁻¹+c⁻¹+d⁻¹) x +
      dot (a⁻¹+b⁻¹+d⁻¹) x + dot (a⁻¹+b⁻¹+c⁻¹) x =
    2*dot (a⁻¹+b⁻¹+c⁻¹+d⁻¹) x + dot a⁻¹ x + dot b⁻¹ x + dot c⁻¹ x + dot d⁻¹ x := by
  have hx : D a⁻¹ (D b⁻¹ (D c⁻¹ (D d⁻¹
      ((fun x ↦ swing (a*x)) + (fun x ↦ swing (b*x)) +
       (fun x ↦ swing (c*x)) + (fun x ↦ swing (d*x)))))) x = 0 := by
    simp only [D, Pi.add_apply, h, sub_self]
  simp only [D_add, Pi.add_apply] at hx
  rw [D_comm a⁻¹ b⁻¹, D_comm a⁻¹ c⁻¹, D_comm a⁻¹ d⁻¹ (fun x ↦ swing (a*x)),
      D_swing a ha, D_comm b⁻¹ c⁻¹ (D d⁻¹ (fun x ↦ swing (b*x))),
      D_comm b⁻¹ d⁻¹ (fun x ↦ swing (b*x)), D_swing b hb,
      D_comm c⁻¹ d⁻¹ (fun x ↦ swing (c*x)), D_swing c hc, D_swing d hd] at hx
  simp only [D, D_dot, zero_add] at hx
  simp only [add_assoc (_ : ZMod p), add_left_comm (_ : ZMod p),
    add_comm (_ : ZMod p)] at hx ⊢
  have hp : (p : ℤ) ≠ 0 := by have := (Fact.out : p.Prime).pos; omega
  apply mul_left_cancel₀ hp
  linarith


private theorem triple_opp {a b c d : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ x, swing (a*x) + swing (b*x) + swing (c*x) + swing (d*x) = 0) :
    b⁻¹+c⁻¹=0 ∨ a⁻¹+c⁻¹=0 ∨ a⁻¹+b⁻¹=0 := by
  have ha' := inv_ne_zero ha
  have hb' := inv_ne_zero hb
  have hc' := inv_ne_zero hc
  have hd' := inv_ne_zero hd
  have tot : a⁻¹+b⁻¹+c⁻¹+d⁻¹ = 0 := by
    by_contra hn
    have ht := delta_equation ha hb hc hd h 0
    simp only [dot, if_neg (Ne.symm ha'), if_neg (Ne.symm hb'),
      if_neg (Ne.symm hc'), if_neg (Ne.symm hd'), if_neg (Ne.symm hn)] at ht
    split_ifs at ht <;> omega
  by_cases hp : p = 2
  · have hv (u : ZMod p) (hu : u ≠ 0) : u = 1 := by
      have := ZMod.val_lt u
      have := ZMod.val_pos.mpr hu
      rw [← ZMod.natCast_zmod_val u, show u.val = 1 by omega]
      simp
    left
    rw [hv _ hb', hv _ hc']
    have h2 := ZMod.natCast_self p
    norm_cast
    simpa [hp] using h2
  have hne : d⁻¹ ≠ a⁻¹+b⁻¹+c⁻¹ := by
    intro hh
    rw [← hh, ← two_mul] at tot
    have h2 : (2 : ZMod p) ≠ 0 := by
      have ht : 2 < p := by have := (Fact.out : p.Prime).two_le; omega
      have hn := ZMod.val_natCast_of_lt ht
      intro hzero
      norm_num at hn
      rw [hzero, ZMod.val_zero] at hn
      contradiction
    exact (mul_ne_zero h2 hd') tot
  have hh := delta_equation ha hb hc hd h d⁻¹
  rw [tot] at hh
  by_contra! hn
  have hn1 (u : ZMod p) (hu : u ≠ 0) : d⁻¹ ≠ u + d⁻¹ := by
    rw [ne_eq, ← sub_eq_iff_eq_add, sub_self]
    exact Ne.symm hu
  simp only [dot, if_neg hd', if_neg hne, if_neg (hn1 _ hn.1),
    if_neg (hn1 _ hn.2.1), if_neg (hn1 _ hn.2.2)] at hh
  split_ifs at hh <;> omega

/-- Four zero-sum sawtooth functions necessarily contain an opposite pair
among the first three, even over the field of two elements. -/
theorem four_cancellation {a b c d : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ x, swing (a*x) + swing (b*x) + swing (c*x) + swing (d*x) = 0) :
    b+c=0 ∨ a+c=0 ∨ a+b=0 := by
  have hi (u v : ZMod p) (huv : u⁻¹ + v⁻¹ = 0) : u + v = 0 := by
    rw [add_eq_zero_iff_eq_neg, ← inv_neg, inv_inj] at huv
    exact add_eq_zero_iff_eq_neg.mpr huv
  exact (triple_opp ha hb hc hd h).imp (hi _ _) (Or.imp (hi _ _) (hi _ _))

assert_kernel_only four_cancellation

end EmptySimplexRigidity
