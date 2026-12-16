import TetraStereo.Combinatorics.LeapInverseFormula

/-!
# The clipping law on exponents and on observations

Every coordinate of a signal has a measured component. A block whose
error exceeds the whole displacement cannot further enlarge it. This
gives the saturation equation below. On the dual reading it becomes
a reconstruction identity valid even on the boundary of the cube.
-/
namespace TetraStereo.Combinatorics.Inverse
open Set
noncomputable section

variable {I : Type}

structure Law (I : Type) where
  form : Form I
  d : ℕ
  positive : 0 < d
  bound : ∀ r : I → ℝ, (∀ i, 0 ≤ r i) → ∃ i, form.weight r / (d:ℝ) ≤ r i
  clip : ∀ r : I → ℝ, (∀ i, 0 ≤ r i) →
    form.weight (fun i => max (r i) (form.weight r / (d:ℝ))) = form.weight r

namespace Law

variable (p : Law I)

def rate (r : I → ℝ) := p.form.weight r / (p.d:ℝ)

theorem dpos : (0:ℝ) < p.d := Nat.cast_pos.mpr p.positive

theorem rate_pos {r : I → ℝ} (hr : ∀ i, 0 < r i) : 0 < p.rate r :=
  div_pos (p.form.pos hr) p.dpos

def root (y : ℝ) := y ^ (p.d:ℝ)⁻¹

theorem root_continuous : Continuous p.root :=
  Real.continuous_rpow_const (inv_nonneg.mpr p.dpos.le)

theorem root_pow {y : ℝ} (hy : 0 ≤ y) : p.root y ^ p.d = y := by
  rw [root,← Real.rpow_natCast,Real.rpow_inv_rpow hy p.dpos.ne']

theorem root_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : p.root x ≤ p.root y :=
  Real.rpow_le_rpow hx h (inv_nonneg.mpr p.dpos.le)

theorem root_zero : p.root 0 = 0 := Real.zero_rpow (inv_ne_zero p.dpos.ne')

theorem root_cube {z : I → ℝ} (hz : Cube z) : Cube (fun i => p.root (z i)) :=
  fun i => ⟨Real.rpow_nonneg (hz i).1 _,
    Real.rpow_le_one (hz i).1 (hz i).2 (inv_nonneg.mpr p.dpos.le)⟩

def g (z : I → ℝ) (i : I) := min (p.form.val z) (z i ^ p.d)

theorem g_bounds {z : I → ℝ} (hz : Cube z) (i : I) :
    0 ≤ p.g z i ∧ p.g z i ≤ p.form.val z :=
  ⟨le_min (p.form.range hz).1 (pow_nonneg (hz i).1 _),min_le_left _ _⟩

theorem g_continuous : Continuous p.g :=
  continuous_pi fun i => p.form.continuous_val.min ((continuous_apply i).pow p.d)

theorem g_zero : p.g 0 = 0 := by
  ext i
  simp [g,Form.val_zero,zero_pow p.positive.ne']

/-- Taking the d-th root of each clipped reading. -/
def back (z : I → ℝ) (i : I) := p.root (p.g z i)

theorem back_cube {z : I → ℝ} (hz : Cube z) : Cube (p.back z) :=
  p.root_cube (z := p.g z) fun i =>
    ⟨(p.g_bounds hz i).1,(p.g_bounds hz i).2.trans (p.form.range hz).2⟩

theorem back_continuous : Continuous p.back :=
  continuous_pi fun i => p.root_continuous.comp ((continuous_apply i).comp p.g_continuous)

private theorem back_pow {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (r : I → ℝ) :
    p.back (fun i => t ^ r i) = fun i => t ^ max (r i) (p.rate r) := by
  funext i
  have h : p.root (t ^ p.form.weight r) = t ^ p.rate r := by
    rw [root,← Real.rpow_mul ht.le,rate,div_eq_mul_inv]
  have h' : p.root ((t ^ r i) ^ p.d) = t ^ r i := by
    rw [root,← Real.rpow_natCast,Real.rpow_rpow_inv (Real.rpow_nonneg ht.le _) p.dpos.ne']
  have step : p.root (min (t ^ p.form.weight r) ((t ^ r i)^p.d)) =
      min (t ^ p.rate r) (t ^ r i) := by
    refine Eq.trans ?_ (congrArg₂ min h h')
    rcases le_total (t ^ p.form.weight r) ((t ^ r i)^p.d) with e | e
    · rw [min_eq_left e,min_eq_left (p.root_mono (Real.rpow_nonneg ht.le _) e)]
    · rw [min_eq_right e,min_eq_right
        (p.root_mono (pow_nonneg (Real.rpow_nonneg ht.le _) _) e)]
  rw [back,g,p.form.dual ht ht',step]
  rcases le_total (r i) (p.rate r) with he | he
  · rw [max_eq_right he,min_eq_left (Real.rpow_le_rpow_of_exponent_ge ht ht' he)]
  · rw [max_eq_left he,min_eq_right (Real.rpow_le_rpow_of_exponent_ge ht ht' he)]

private theorem back_positive {z : I → ℝ} (hz : Cube z) (hp : ∀ i, 0 < z i) :
    p.form.val (p.back z) = p.form.val z := by
  let t : ℝ := 1/2
  have ht : 0 < t := by norm_num [t]
  have ht' : t < 1 := by norm_num [t]
  let r := fun i => Real.log (z i) / Real.log t
  have hr : ∀ i, 0 ≤ r i := fun i =>
    div_nonneg_of_nonpos (Real.log_nonpos (hz i).1 (hz i).2) (Real.log_neg ht ht').le
  have ez : z = fun i => t ^ r i := by
    funext i
    dsimp [r]
    rw [Real.rpow_def_of_pos ht,mul_div_cancel₀ _ (Real.log_neg ht ht').ne,Real.exp_log (hp i)]
  have ec : p.form.weight (fun i => max (r i) (p.rate r)) = p.form.weight r :=
    p.clip r hr
  rw [ez,p.back_pow ht ht'.le,p.form.dual ht ht'.le,ec,p.form.dual ht ht'.le]

/-- The identity holds on the entire cube, including vanishing coordinates. -/
theorem back_exact {z : I → ℝ} (hz : Cube z) :
    p.form.val (p.back z) = p.form.val z := by
  let w : ℝ → I → ℝ := fun s i => max (z i) s
  have hw : Continuous w := continuous_pi fun i => continuous_const.max continuous_id
  have eq : EqOn (fun s => p.form.val (p.back (w s))) (fun s => p.form.val (w s))
      (Ioc (0:ℝ) 1) := by
    intro s hs
    exact p.back_positive (fun i => ⟨(hz i).1.trans (le_max_left _ _),
      max_le (hz i).2 hs.2⟩) (fun i => hs.1.trans_le (le_max_right _ _))
  have cl := eq.closure (p.form.continuous_val.comp (p.back_continuous.comp hw))
    (p.form.continuous_val.comp hw)
  have ew : w 0 = z := funext fun i => max_eq_left (hz i).1
  have h := cl (x := (0:ℝ)) (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩)
  simpa only [ew] using h

/-- The largest height compatible with zero in the other sheet. -/
theorem cross_bound {z e : I → ℝ} (hz : Cube z) (he : Cube e)
    (h : ∀ i, p.g z i ≤ e i) :
    p.form.val z ≤ p.form.val (fun i => p.root (e i)) := by
  rw [← p.back_exact hz]
  exact p.form.mono (p.back_cube hz) (p.root_cube he)
    fun i => p.root_mono (p.g_bounds hz i).1 (h i)

/-- The reading on the explicit extremizing trajectory. -/
theorem value {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (r : I → ℝ) :
    p.form.val (fun i => p.root (t ^ r i)) = t ^ p.rate r := by
  have he : (fun i => p.root (t ^ r i)) = fun i => p.root t ^ r i := by
    funext i
    rw [root,root,← Real.rpow_mul ht.le,← Real.rpow_mul ht.le,mul_comm]
  have h₀ : 0 < p.root t := Real.rpow_pos_of_pos ht _
  have h₁ : p.root t ≤ 1 := Real.rpow_le_one ht.le ht' (inv_nonneg.mpr p.dpos.le)
  rw [he,p.form.dual h₀ h₁,root,← Real.rpow_mul ht.le,rate,div_eq_mul_inv,mul_comm]

end Law
assert_kernel_only Law.rate_pos
assert_kernel_only Law.back_exact
assert_kernel_only Law.cross_bound
assert_kernel_only Law.value
end
end TetraStereo.Combinatorics.Inverse
