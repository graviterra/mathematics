import TetraStereo.Combinatorics.UniversalErasurePrime

/-! # Exact prefix support and the asymptotics of its envelope

The argument uses both kinds of contact. Every late window has an active
prefix, and every large prefix is active somewhere late. No regularity of
the gaps between consecutive clocks is assumed. -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

def WitnessScale (C D : ℕ → ℕ) (m : ℕ) : ℝ :=
  exp (log (C m : ℝ) / m - log (D m : ℝ) / (2*m)) / 2

/-- Prime number theorem input in geometric mean form. -/
def PrimorialLaw (C : ℕ → ℕ) :=
  Tendsto (fun m : ℕ => exp (1 + log (C m : ℝ) / m) / ((m : ℝ) * log m)) atTop (𝓝 1)

def ridge (a : ℕ → ℝ) (m : ℕ) (x : ℝ) := (m : ℝ) * x / (2 * exp x) * (x - a m)
def scale (a : ℕ → ℝ) (m : ℕ) := (m : ℝ) * log m / (2 * exp (1 + a m))

structure Envelope (W : ℝ → ℝ) (a : ℕ → ℝ) : Prop where
  pos : ∀ m, 0 ≤ a m
  lower : ∀ m x, 0 < x → ridge a m x ≤ W x
  active : ∃ M : ℝ → ℕ, Tendsto M atTop atTop ∧ ∀ᶠ x in atTop, W x = ridge a (M x) x
  touch : ∃ X : ℕ → ℝ, Tendsto X atTop atTop ∧ ∀ᶠ m in atTop, W (X m) = ridge a m (X m)

/-- Equality of the two sets of strict asymptotic bounds. This records
both lower and upper oscillation, including divergent upper envelopes. -/
def SameBounds {ι κ : Type} [Preorder ι] [Preorder κ] (f : ι → ℝ) (g : κ → ℝ) :=
  (∀ l : ℝ, (∀ z < l, ∀ᶠ i in atTop, z < f i) ↔ (∀ z < l, ∀ᶠ i in atTop, z < g i)) ∧
  (∀ l : ℝ, (∀ z > l, ∀ᶠ i in atTop, f i < z) ↔ (∀ z > l, ∀ᶠ i in atTop, g i < z))

theorem SameBounds.limit {ι κ : Type} [Preorder ι] [Preorder κ] {f : ι → ℝ} {g : κ → ℝ}
    (h : SameBounds f g) (l : ℝ) :
    Tendsto f atTop (𝓝 l) ↔ Tendsto g atTop (𝓝 l) := by
  rw [tendsto_order,tendsto_order]
  exact and_congr (h.1 l) (h.2 l)

namespace Envelope

variable {W : ℝ → ℝ} {a : ℕ → ℝ} (h : Envelope W a)
include h

theorem nonneg (x : ℝ) (p : 0 < x) : 0 ≤ W x := by
  simpa [ridge] using h.lower 0 x p

/-- A comparison valid at every active point, with an arbitrarily
small multiplicative slack and a uniformly decaying remainder. -/
theorem upper {b z : ℝ} (bp : 0 < b) (lt : b < z) :
    ∀ᶠ x : ℝ in atTop, ∀ m, scale a m ≤ b → ridge a m x < z := by
  let k := z / b
  have kp : 1 < k := (one_lt_div bp).mpr lt
  have k0 : 0 < k := zero_lt_one.trans kp
  let r := 1 - 1/k
  have rp : 0 < r := sub_pos.mpr ((div_lt_one k0).mpr kp)
  have ep := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.const_mul_atTop rp)
  have zp : 0 < z := bp.trans lt
  filter_upwards [eventually_gt_atTop (0:ℝ),ep.eventually (gt_mem_nhds
    (show 0 < 2 * r^2 * z by positivity))] with x xp e
  intro m hb
  by_cases small : x < k * log m
  · have main : ridge a m x ≤ (m:ℝ) * x / (2 * exp (1 + a m)) := by
      have t := Real.add_one_le_exp (x - (1 + a m))
      rw [Real.exp_sub] at t
      have u : x - a m ≤ exp x / exp (1 + a m) := by linarith
      exact (mul_le_mul_of_nonneg_left u (show 0 ≤ (m:ℝ)*x/(2 * exp x) by positivity)).trans
        (by field_simp; exact le_rfl)
    by_cases m0 : m = 0
    · simpa [m0,ridge] using zp
    refine lt_of_le_of_lt main (lt_of_lt_of_le ?_ (show k * scale a m ≤ z from
      (mul_le_mul_of_nonneg_left hb k0.le).trans (by rw [show k = z/b from rfl,div_mul_cancel₀ _ bp.ne'])))
    unfold scale
    rw [← mul_div_assoc, mul_left_comm k]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left small (by positivity)) (by positivity)
  have bound : (m : ℝ) ≤ exp (x/k) := by
    by_cases m0 : m = 0
    · simpa [m0] using (exp_pos (x/k)).le
    exact (log_le_iff_le_exp (by positivity)).mp
      ((le_div_iff₀ k0).mpr (by rw [mul_comm]; exact le_of_not_gt small))
  have eq : exp (x/k) / exp x = exp (-(r*x)) := by
    rw [← Real.exp_sub]
    congr 1
    unfold r
    ring
  change (r*x)^2 * exp (-(r*x)) < 2 * r^2 * z at e
  calc
    ridge a m x ≤ (m:ℝ) * x / (2 * exp x) * x :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (h.pos m)) (by positivity)
    _ ≤ exp (x/k) * x / (2 * exp x) * x := by gcongr
    _ = (r*x)^2 * exp (-(r*x)) / (2*r^2) := by rw [← eq]; field_simp
    _ < z := (div_lt_iff₀ (by positivity)).mpr (by linarith)

/-- The top of the prefix ridge controls its scale. Evaluating first at
log m handles any prefix whose proposed optimum is too early. -/
theorem to_upper {b : ℝ} (bound : ∀ᶠ x in atTop, W x < b) :
    ∀ᶠ m in atTop, scale a m < b := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨t,ht⟩ := eventually_atTop.mp bound
  filter_upwards [lim.eventually (eventually_ge_atTop t),
    lim.eventually (eventually_gt_atTop (0:ℝ)), lim.eventually (eventually_gt_atTop (2*b)),
    eventually_gt_atTop (0:ℕ)] with m mt mp mb m0
  change t ≤ log m at mt
  change 0 < log m at mp
  change 2*b < log m at mb
  have lo : log m ≤ 1 + a m := by
    by_contra! big
    have r := (h.lower m _ mp).trans_lt (ht _ mt)
    rw [ridge,Real.exp_log (by positivity)] at r
    have e : (m:ℝ) * log m / (2 * m) = log m / 2 := by field_simp
    rw [e] at r
    nlinarith
  have u := (h.lower m _ (mp.trans_le lo)).trans_lt (ht _ (mt.trans lo))
  rw [ridge,add_sub_cancel_right,mul_one] at u
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg m)) (by positivity)) u

theorem to_lower {z b : ℝ} (zb : z < b) (bp : 0 < b)
    (lo : ∀ᶠ m in atTop, b < scale a m) : ∀ᶠ x in atTop, z < W x := by
  have lim : Tendsto (fun x : ℝ => 2*b * exp x / x) atTop atTop := by
    simpa [pow_one,← mul_div_assoc] using
      (Real.tendsto_exp_div_pow_atTop 1).const_mul_atTop (show 0 < 2*b by positivity)
  have small : Tendsto (fun x : ℝ => x / (2*exp x)) atTop (𝓝 0) := by
    simpa [pow_one,Real.exp_neg,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div_const 2
  filter_upwards [lim.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_nat_floor_atTop.comp lim).eventually lo,
    small.eventually (gt_mem_nhds (sub_pos.mpr zb)),
    eventually_gt_atTop (2*b)] with x one good sm big
  have xp := (show 0 < 2*b by positivity).trans big
  let m := ⌊2*b * exp x / x⌋₊
  change b < scale a m at good
  have mp : 0 < m := Nat.floor_pos.mpr one
  have fl : (m:ℝ) ≤ 2*b * exp x / x := Nat.floor_le (by positivity)
  have lx : log m ≤ x := (Real.log_le_iff_le_exp (by positivity)).mpr
    (fl.trans ((div_le_iff₀ xp).mpr (by rw [mul_comm (exp x)]; gcongr)))
  have am : 1 + a m ≤ x := by
    apply Real.exp_le_exp.mp
    have e := (lt_div_iff₀ (show 0 < 2 * exp (1 + a m) by positivity)).mp good
    have l := (le_div_iff₀ xp).mp fl
    have s := mul_le_mul_of_nonneg_left lx (Nat.cast_nonneg m)
    exact le_of_mul_le_mul_left (by linarith only [e,l,s] : (2*b)*exp (1+a m) ≤ (2*b)*exp x) (by positivity)
  have l := (div_lt_iff₀ xp).mp (Nat.lt_floor_add_one (2*b*exp x/x))
  change 2*b*exp x < ((m:ℝ)+1)*x at l
  have s := (div_lt_iff₀ (show 0 < 2*exp x by positivity)).mp sm
  calc
    z < (m:ℝ)*x / (2*exp x) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ ridge a m x := le_mul_of_one_le_right (by positivity) (by linarith)
    _ ≤ W x := h.lower m x xp

theorem bounds : SameBounds W (scale a) := by
  obtain ⟨M,mt,active⟩ := h.active
  obtain ⟨X,xt,touch⟩ := h.touch
  have pos : ∀ᶠ m in atTop, 0 ≤ scale a m := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have nn := Real.log_nonneg (show 1 ≤ (m:ℝ) by exact_mod_cast hm)
    unfold scale
    positivity
  constructor
  · intro l
    constructor
    · intro lo z zl
      by_cases nz : z < 0
      · exact pos.mono fun m hm => nz.trans_le hm
      obtain ⟨b,zb,bl⟩ := exists_between zl
      obtain ⟨c,bc,cl⟩ := exists_between bl
      filter_upwards [xt.eventually (lo c cl),xt.eventually
        (h.upper ((le_of_not_gt nz).trans_lt zb) bc),touch] with m good up eq
      by_contra! bad
      exact (up m (bad.trans zb.le)).not_ge (eq ▸ good.le)
    intro lo z zl
    by_cases nz : z < 0
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
      exact nz.trans_le (h.nonneg x xp)
    obtain ⟨b,zb,bl⟩ := exists_between zl
    exact h.to_lower zb ((le_of_not_gt nz).trans_lt zb) (lo b bl)
  intro l
  constructor
  · exact fun up z zl => h.to_upper (up z zl)
  intro up z zl
  have lp : 0 ≤ l := by
    by_contra! neg
    obtain ⟨_,p,q⟩ := (pos.and (up 0 neg)).exists
    exact q.not_ge p
  obtain ⟨b,lb,bz⟩ := exists_between zl
  filter_upwards [mt.eventually (up b lb),h.upper (lp.trans_lt lb) bz,
    active] with x good u eq
  rw [eq]
  exact u _ good.le

end Envelope
end
assert_kernel_only SameBounds.limit
assert_kernel_only Envelope.upper
assert_kernel_only Envelope.to_upper
assert_kernel_only Envelope.to_lower
assert_kernel_only Envelope.bounds
end TetraStereo.Combinatorics.Universal.Erasure
