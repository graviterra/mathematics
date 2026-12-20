import TetraStereo.HollowBarycentric

/-!
# A determinant budget for the final retained mass

The prefix comparison pays for one factor of the reference residual.
A tangent estimate using the last retained mass pays for the other one.
The omitted mass is charged at its exact ratio to the last retained mass.
The numerical argument is independent of the geometric source of that ratio.
-/

noncomputable section

namespace Hollow.Bary

open Real Finset

assert_kernel_only Hollow.Bary.comparison
#print axioms Hollow.Bary.comparison

private theorem ratio_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y-x)/x ∧
    (log y - log x = (y-x)/x → y = x) := by
  rw [← log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  refine ⟨log_le_sub_one_of_pos (div_pos hy hx), fun h => ?_⟩
  by_contra ne
  exact (log_lt_sub_one_of_pos (div_pos hy hx) (mt (div_eq_one_iff_eq hx.ne').mp ne)).ne h

private theorem ref_pos {u : ℕ} (hu : 0 < u) (n : ℕ) : 0 < residual u n := by
  have hp : 0 < (f u n : ℝ) := by
    induction n with
    | zero => simpa only [f] using Nat.cast_pos.mpr hu
    | succ i ih => rw [f,Nat.cast_mul,Nat.cast_add,Nat.cast_one]; positivity
  exact div_pos (Nat.cast_pos.mpr hu) hp

variable {u n : ℕ} {b : ℕ → ℝ} {x m : ℝ}

/-- The logarithmic loss is bounded by the exact omitted-to-retained ratio.
Equality forces the last retained mass to be the reference residual. -/
theorem det_log_budget (a : Admissible u b n) (hx : 0 < x)
    (last : n = 0 ∨ x ≤ b (n-1)) :
    log (residual u n ^ 2) - log (prod u b n * x) ≤ (tail b n - x) / x ∧
    (log (residual u n ^ 2) - log (prod u b n * x) = (tail b n - x) / x →
      x = residual u n) := by
  have hp : 0 < prod u b n :=
    Finset.prod_pos fun i hi => div_pos (a.pos i (mem_range.mp hi)) (Nat.cast_pos.mpr a.grid)
  have h := (comparison a n le_rfl).2.2 x hx last
  obtain ⟨ht,he⟩ := ratio_tangent hx (ref_pos a.grid n)
  have split : (tail b n - x) / x =
      (tail b n - residual u n) / x + (residual u n - x) / x := by
    rw [← add_div,sub_add_sub_cancel]
  rw [log_pow,log_mul hp.ne' hx.ne',split]
  norm_num
  constructor
  · linarith only [h,ht]
  · intro eq
    exact (he (by linarith only [eq,h,ht])).symm

/-- A positive real multiplier suffices. The ratio hypothesis absorbs the loss
and is strict on the logarithmic scale for every multiplier other than one. -/
theorem det_budget_pos (a : Admissible u b n) (hx : 0 < x)
    (last : n = 0 ∨ x ≤ b (n-1)) (hm : 0 < m)
    (h : (tail b n - x) / x ≤ 1 - 1/m) :
    residual u n ^ 2 ≤ m * prod u b n * x ∧
    (residual u n ^ 2 = m * prod u b n * x →
      m = 1 ∧ x = tail b n ∧ tail b n = residual u n ∧
      ∀ i, i < n → b i = part u i) := by
  have hp : 0 < prod u b n :=
    Finset.prod_pos fun i hi => div_pos (a.pos i (mem_range.mp hi)) (Nat.cast_pos.mpr a.grid)
  have hr := ref_pos a.grid n
  obtain ⟨hpref,hpin⟩ := det_log_budget a hx last
  obtain ⟨ht,he⟩ := ratio_tangent hm zero_lt_one
  rw [log_one,sub_div,div_self hm.ne'] at ht he
  have hlog : 1 - 1 / m ≤ log m := by linarith only [ht]
  have hrhs : log (m * prod u b n * x) = log m + log (prod u b n * x) := by
    rw [mul_assoc,log_mul hm.ne' (mul_pos hp hx).ne']
  constructor
  · apply (log_le_log_iff (pow_pos hr 2) (mul_pos (mul_pos hm hp) hx)).mp
    rw [hrhs]
    exact sub_le_iff_le_add.mp (hpref.trans (h.trans hlog))
  · intro eq
    have eqlog := congrArg log eq
    rw [hrhs] at eqlog
    have hm1 : m = 1 := (he (by linarith only [eqlog,hpref,h,ht])).symm
    have hxR := hpin (by linarith only [eqlog,hpref,h,hlog])
    have hxT : x = tail b n := by
      rw [hm1,div_one,sub_self] at h
      have ht' : tail b n - x ≤ 0 := by simpa using (div_le_iff₀ hx).mp h
      exact le_antisymm (hxR.le.trans (comparison a n le_rfl).1) (sub_nonpos.mp ht')
    have htR := hxT.symm.trans hxR
    exact ⟨hm1,hxT,htR,(comparison a n le_rfl).2.1 htR⟩

/-- The determinant inequality and rigidity for a multiplier at least one. -/
theorem det_budget (a : Admissible u b n) (hx : 0 < x)
    (last : n = 0 ∨ x ≤ b (n-1)) (hm : 1 ≤ m)
    (h : (tail b n - x) / x ≤ 1 - 1/m) :
    residual u n ^ 2 ≤ m * prod u b n * x ∧
    (residual u n ^ 2 = m * prod u b n * x →
      m = 1 ∧ x = tail b n ∧ tail b n = residual u n ∧
      ∀ i, i < n → b i = part u i) :=
  det_budget_pos a hx last (zero_lt_one.trans_le hm) h

end Hollow.Bary

assert_kernel_only Hollow.Bary.det_log_budget
#print axioms Hollow.Bary.det_log_budget
assert_kernel_only Hollow.Bary.det_budget_pos
#print axioms Hollow.Bary.det_budget_pos
assert_kernel_only Hollow.Bary.det_budget
#print axioms Hollow.Bary.det_budget

namespace Hollow.Bary

open Real Finset

variable {u n : ℕ} {b : ℕ → ℝ} {x m : ℝ}

/-- No prefix can saturate the potential unless it is the reference prefix.
To descend, first move the denominator up to the smallest retained coordinate.
This does not lose equality because the tail excess is nonnegative. -/
theorem comparison_rigid (a : Admissible u b n) (i : ℕ) (hi : i ≤ n)
    (t : ℝ) (ht : 0 < t) (last : i = 0 ∨ t ≤ b (i-1))
    (heq : log (residual u i) - log (prod u b i) = (tail b i - residual u i) / t) :
    tail b i = residual u i := by
  induction i generalizing t with
  | zero =>
    have hu : 0 < (u : ℝ) := Nat.cast_pos.mpr a.grid
    simp [tail,residual,f,hu.ne']
  | succ i ih =>
    have hu : 0 < (u : ℝ) := Nat.cast_pos.mpr a.grid
    have hb := a.pos i hi
    have hp : 0 < part u i := div_pos hu (by positivity)
    have hprod : 0 < prod u b i :=
      Finset.prod_pos fun j hj => div_pos (a.pos j (by have := mem_range.mp hj; omega)) hu
    have it : i = 0 ∨ b i ≤ b (i-1) := by
      by_cases hz : i = 0
      · exact Or.inl hz
      right
      have hh := a.ordered (i-1) (by omega)
      rwa [show i-1+1 = i by omega] at hh
    have pref := (comparison a i (by omega)).2.2 (b i) hb it
    have hi' := comparison a (i+1) hi
    have he : log (residual u (i+1)) - log (prod u b (i+1)) =
        (tail b (i+1) - residual u (i+1)) / b i :=
      le_antisymm (hi'.2.2 (b i) hb (Or.inr le_rfl))
        ((div_le_div_of_nonneg_left (sub_nonneg.mpr hi'.1) ht
          (last.resolve_left (by omega))).trans heq.symm.le)
    have hf : 0 < (f u i : ℝ) := by
      by_contra! hn
      exact (ref_pos a.grid i).not_ge (div_nonpos_of_nonneg_of_nonpos hu.le hn)
    have step : residual u (i+1) = residual u i - part u i ∧
        residual u (i+1) = residual u i * (part u i / u) := by
      unfold residual part
      rw [f,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      constructor <;> field_simp
      ring
    have del : tail b (i+1) - residual u (i+1) =
        (tail b i - residual u i) + (part u i - b i) := by
      rw [step.1]
      unfold tail
      rw [sum_range_succ]; ring
    rw [del,add_div,step.2,
      show prod u b (i+1) = prod u b i * (b i / u) by rw [prod,prod,prod_range_succ],
      log_mul (ref_pos a.grid i).ne' (div_pos hp hu).ne',
      log_mul hprod.ne' (div_pos hb hu).ne',log_div hp.ne' hu.ne',log_div hb.ne' hu.ne'] at he
    obtain ⟨tan,rigid⟩ := ratio_tangent hb hp
    have pin := rigid (by linarith only [he,pref,tan])
    have old := ih (by omega) (b i) hb it (by linarith only [he,pref,tan])
    linarith only [del,pin,old]

/-- A stronger threshold. The omitted ratio can reach log m, with full
rigidity even at that endpoint. -/
theorem det_budget_log (a : Admissible u b n) (hx : 0 < x)
    (last : n = 0 ∨ x ≤ b (n-1)) (hm : 0 < m)
    (h : (tail b n - x) / x ≤ log m) :
    residual u n ^ 2 ≤ m * prod u b n * x ∧
    (residual u n ^ 2 = m * prod u b n * x →
      m = 1 ∧ x = tail b n ∧ tail b n = residual u n ∧
      ∀ i, i < n → b i = part u i) := by
  have hp : 0 < prod u b n :=
    Finset.prod_pos fun i hi => div_pos (a.pos i (mem_range.mp hi)) (Nat.cast_pos.mpr a.grid)
  obtain ⟨hpref,hpin⟩ := det_log_budget a hx last
  have hrhs : log (m * prod u b n * x) = log m + log (prod u b n * x) := by
    rw [mul_assoc,log_mul hm.ne' (mul_pos hp hx).ne']
  constructor
  · apply (log_le_log_iff (pow_pos (ref_pos a.grid n) 2) (mul_pos (mul_pos hm hp) hx)).mp
    rw [hrhs]
    exact sub_le_iff_le_add.mp (hpref.trans h)
  · intro eq
    have eqlog := congrArg log eq
    rw [hrhs] at eqlog
    have he := le_antisymm hpref (by linarith only [h,eqlog])
    have hxR := hpin he
    have htR : tail b n = residual u n := by
      apply comparison_rigid a n le_rfl x hx last
      rw [log_pow,log_mul hp.ne' hx.ne',hxR] at he
      norm_num at he
      rw [hxR]
      linarith only [he]
    have hm1 : m = 1 := by
      have hzero : log m = 0 := by
        have he' : (tail b n - x) / x = 0 := by rw [hxR,htR,sub_self,zero_div]
        linarith only [he,he',eqlog]
      exact Real.log_injOn_pos (Set.mem_Ioi.mpr hm) (Set.mem_Ioi.mpr zero_lt_one)
        (hzero.trans log_one.symm)
    exact ⟨hm1,hxR.trans htR.symm,htR,(comparison a n le_rfl).2.1 htR⟩

end Hollow.Bary

assert_kernel_only Hollow.Bary.comparison_rigid
#print axioms Hollow.Bary.comparison_rigid
assert_kernel_only Hollow.Bary.det_budget_log
#print axioms Hollow.Bary.det_budget_log

namespace Hollow.Bary

open Real

variable {u n : ℕ} {b : ℕ → ℝ} {x m : ℝ}

/-- Rational witnesses for determinant thresholds, avoiding numerical
evaluation of the exponential. -/
theorem det_budget_power (a : Admissible u b n) (hx : 0 < x)
    (last : n = 0 ∨ x ≤ b (n-1)) (hm : 1 < m)
    (k : ℕ) (r : ℝ) (hr : 0 < r) (hpow : r ^ k ≤ m)
    (h : (tail b n - x) / x ≤ k * (1 - 1/r)) :
    residual u n ^ 2 < m * prod u b n * x := by
  have hlog : (tail b n - x) / x ≤ log m := by
    refine h.trans (le_trans ?_ (log_le_log (pow_pos hr k) hpow))
    rw [log_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    have ht := (ratio_tangent hr zero_lt_one).1
    rw [log_one,sub_div,div_self hr.ne'] at ht
    linarith only [ht]
  obtain ⟨hle,heq⟩ := det_budget_log a hx last (zero_lt_one.trans hm) hlog
  exact lt_of_le_of_ne hle fun he => hm.ne (heq he).1.symm

/-- At index at least three, one omitted coordinate no larger than the
last retained one is always affordable. -/
theorem det_budget_three (a : Admissible u b n) (hx : 0 < x)
    (last : n = 0 ∨ x ≤ b (n-1)) (hm : 3 ≤ m)
    (h : tail b n - x ≤ x) :
    residual u n ^ 2 < m * prod u b n * x := by
  apply det_budget_power a hx last (by linarith) 6 (6/5) (by norm_num)
  · exact le_trans (by norm_num) hm
  · convert (div_le_one hx).mpr h using 1
    norm_num

/-- At index at least two, a two-thirds ratio already gives strictness. -/
theorem det_budget_two (a : Admissible u b n) (hx : 0 < x)
    (last : n = 0 ∨ x ≤ b (n-1)) (hm : 2 ≤ m)
    (h : (tail b n - x) / x ≤ 2 / 3) :
    residual u n ^ 2 < m * prod u b n * x := by
  apply det_budget_power a hx last (by linarith) 9 (27/25) (by norm_num)
  · exact le_trans (by norm_num) hm
  · exact h.trans (by norm_num)

end Hollow.Bary

assert_kernel_only Hollow.Bary.det_budget_power
#print axioms Hollow.Bary.det_budget_power
assert_kernel_only Hollow.Bary.det_budget_three
#print axioms Hollow.Bary.det_budget_three
assert_kernel_only Hollow.Bary.det_budget_two
#print axioms Hollow.Bary.det_budget_two
