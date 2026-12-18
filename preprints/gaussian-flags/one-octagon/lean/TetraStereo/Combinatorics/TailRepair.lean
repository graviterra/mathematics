import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive odd regrading of a finite signed score

The regrading solves x + x |x| = r X. This separates the two costs of
regrading a pair of independent inputs. Its additive error is at most
2 |xy|, while the squared distance between two regraded pair totals
is at most 2 r times their original absolute distance.

The three comparisons may use different couplings. This matters for
flags because regrading can change the order of sums.
-/
namespace Graviterra.TailRepair
noncomputable section

def expand (x : ℝ) := x + x * |x|

def grade (r X : ℝ) :=
  let a := (Real.sqrt (1 + 4 * r * |X|) - 1) / 2
  if 0 ≤ X then a else -a

private theorem expand_lower {x y : ℝ} (h : y ≤ x) :
    x - y + (x-y)^2 / 2 ≤ expand x - expand y := by
  unfold expand
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (hy.trans h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hy, sq_nonneg (x - y)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonpos hy, abs_of_nonneg hx]
    nlinarith [sq_nonneg (x+y)]
  · rw [abs_of_nonpos hy, abs_of_nonpos hx]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr hx), sq_nonneg (x - y)]

theorem expand_strict : StrictMono expand := by
  intro x y h
  linarith [expand_lower h.le, sq_nonneg (y-x)]

theorem expand_metric (x y : ℝ) :
    |x-y| + (x-y)^2 / 2 ≤ |expand x - expand y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (expand_lower h).trans (le_abs_self _)
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h),
        sub_sq_comm, abs_sub_comm (expand x)]
    exact (expand_lower h).trans (le_abs_self _)

theorem expand_grade {r : ℝ} (hr : 0 ≤ r) (X : ℝ) :
    expand (grade r X) = r * X := by
  have ha := Real.sq_sqrt (show 0 ≤ 1 + 4 * r * |X| by positivity)
  have hb := Real.sqrt_nonneg (1 + 4 * r * |X|)
  have hc : 0 ≤ (Real.sqrt (1 + 4 * r * |X|) - 1) / 2 := by
    nlinarith [mul_nonneg hr (abs_nonneg X)]
  unfold grade expand
  dsimp only
  split
  · next h => rw [abs_of_nonneg hc]; rw [abs_of_nonneg h] at *; nlinarith
  · next h =>
      rw [abs_of_nonpos (neg_nonpos.mpr hc)]
      rw [abs_of_neg (not_le.mp h)] at *
      nlinarith

theorem grade_odd {r : ℝ} (hr : 0 ≤ r) (X : ℝ) :
    grade r (-X) = -grade r X := by
  apply expand_strict.injective
  rw [expand_grade hr, show expand (-grade r X) = -expand (grade r X) by
    unfold expand; rw [abs_neg]; ring, expand_grade hr, mul_neg]

theorem grade_strict {r : ℝ} (hr : 0 < r) : StrictMono (grade r) := by
  intro x y h
  apply expand_strict.lt_iff_lt.mp
  rw [expand_grade hr.le, expand_grade hr.le]
  exact mul_lt_mul_of_pos_left h hr

theorem grade_middle {r : ℝ} (hr : 0 ≤ r) (X Y : ℝ) :
    (grade r X - grade r Y)^2 ≤ 2 * r * |X-Y| := by
  have h := expand_metric (grade r X) (grade r Y)
  rw [expand_grade hr, expand_grade hr, ← mul_sub, abs_mul, abs_of_nonneg hr] at h
  linarith [abs_nonneg (grade r X - grade r Y)]

theorem expand_defect (x y : ℝ) :
    |expand (x+y) - (expand x + expand y)| ≤ 2 * |x| * |y| := by
  have h₁ := abs_abs_sub_abs_le_abs_sub (x+y) x
  have h₂ := abs_abs_sub_abs_le_abs_sub (x+y) y
  rw [add_sub_cancel_left] at h₁
  rw [add_sub_cancel_right] at h₂
  rw [show expand (x+y) - (expand x + expand y) =
      x * (|x+y| - |x|) + y * (|x+y| - |y|) by unfold expand; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg x),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg y)]

theorem grade_side {r : ℝ} (hr : 0 ≤ r) (X Y : ℝ) :
    (grade r X + grade r Y - grade r (X+Y))^2 ≤
    4 * (grade r X)^2 * (grade r Y)^2 := by
  have h := expand_metric (grade r X + grade r Y) (grade r (X+Y))
  rw [expand_grade hr (X+Y), mul_add, ← expand_grade hr X, ← expand_grade hr Y] at h
  have h' := (h.trans (expand_defect _ _))
  have ha : |grade r X + grade r Y - grade r (X+Y)| ≤ 2 * |grade r X| * |grade r Y| :=
    by linarith [sq_nonneg (grade r X + grade r Y - grade r (X+Y))]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
  linarith

theorem grade_balance {r : ℝ} (hr : 0 ≤ r) (X : ℝ) :
    |grade r X| + (grade r X)^2 = r * |X| := by
  have h := congrArg abs (expand_grade hr X)
  unfold expand at h
  rw [← mul_one_add, abs_mul, abs_of_nonneg (show 0 ≤ 1 + |grade r X| by positivity),
    abs_mul, abs_of_nonneg hr] at h
  nlinarith [sq_abs (grade r X)]

structure Law (ι : Type*) [Fintype ι] where
  μ : ι → ℝ
  X : ι → ℝ
  positive : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i = 1
  norm : ∑ i, μ i * |X i| = 1

variable {ι : Type*} [Fintype ι] (p : Law ι)

def moment (r : ℝ) := ∑ i, p.μ i * (grade r (p.X i))^2

def side (r : ℝ) :=
  ∑ i, ∑ j, p.μ i * p.μ j *
    (grade r (p.X i) + grade r (p.X j) - grade r (p.X i + p.X j))^2

theorem side_bound {r : ℝ} (hr : 0 ≤ r) : side p r ≤ 4 * (moment p r)^2 := by
  unfold side moment
  rw [sq, ← mul_assoc, Finset.mul_sum  _ _ (4 : ℝ), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact (mul_le_mul_of_nonneg_left (grade_side hr (p.X i) (p.X j))
    (mul_nonneg (p.positive i) (p.positive j))).trans_eq (by ring)

theorem moment_bound {r : ℝ} (hr : 0 ≤ r) (hb : r ≤ 1/2) :
    r^2/2 ≤ moment p r ∧ moment p r ≤ r := by
  constructor
  · have hle : ∑ i, p.μ i * (r^2 * |p.X i|) ≤
        ∑ i, (p.μ i * (r^2/2) + p.μ i * (grade r (p.X i))^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (p.positive i)
      nlinarith [congrArg (r * ·) (grade_balance hr (p.X i)),
        sq_nonneg (|grade r (p.X i)| - r), sq_abs (grade r (p.X i)),
        mul_le_mul_of_nonneg_right hb (sq_nonneg (grade r (p.X i)))]
    simp_rw [mul_left_comm (p.μ _) (r^2)] at hle
    rw [← Finset.mul_sum, p.norm, Finset.sum_add_distrib,
      ← Finset.sum_mul, p.mass] at hle
    unfold moment
    linarith
  · calc
      moment p r ≤ ∑ i, r * (p.μ i * |p.X i|) := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_left_comm r]
        exact mul_le_mul_of_nonneg_left
          (by linarith [grade_balance hr (p.X i), abs_nonneg (grade r (p.X i))])
          (p.positive i)
      _ = r := by rw [← Finset.mul_sum, p.norm, mul_one]

theorem moment_continuous : Continuous (moment p) := by
  unfold moment
  refine continuous_finset_sum _ fun i _ => ?_
  by_cases h : 0 ≤ p.X i
  · simp only [grade, if_pos h]; fun_prop
  · simp only [grade, if_neg h]; fun_prop

theorem choose_scale {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ (moment p r)^2 = r * ε / 16 := by
  let f := fun r => (moment p r)^2 - r * ε / 16
  have ha : ε/16 ≤ (1:ℝ)/2 := by linarith
  have hf : Continuous f := by
    have hc := moment_continuous p
    unfold f
    fun_prop
  have hlo : f (ε/16) ≤ 0 := by
    obtain ⟨h1,h2⟩ := moment_bound p (by positivity) ha
    have h3 : 0 ≤ moment p (ε/16) := by nlinarith [sq_nonneg (ε/16)]
    unfold f
    nlinarith [pow_le_pow_left₀ h3 h2 2]
  have hhi : 0 ≤ f (1/2) := by
    have h1 := (moment_bound p (by norm_num) (le_refl ((1:ℝ)/2))).1
    unfold f
    nlinarith [sq_nonneg (moment p (1/2) - 1/8)]
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc ha hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (ε/16)) (f (1/2)) from ⟨hlo,hhi⟩)
  exact ⟨r, by linarith [hr.1], hr.2, sub_eq_zero.mp hr'⟩

variable {κ : Type*} [Fintype κ]

def middle (μ X Y : κ → ℝ) (r : ℝ) :=
  ∑ i, μ i * (grade r (X i) - grade r (Y i))^2

theorem middle_bound {μ X Y : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) {r ε : ℝ}
    (hr : 0 ≤ r) (he : ∑ i, μ i * |X i - Y i| ≤ ε) :
    middle μ X Y r ≤ 2 * r * ε := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * r))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (grade_middle hr (X i) (Y i))
    (hμ i)).trans_eq (by ring)

private theorem triangle {d a b c : ℝ} (hd : 0 ≤ d) (ht : d ≤ a + b + c) :
    d^2 ≤ 4*a^2 + 2*b^2 + 4*c^2 := by
  nlinarith [pow_le_pow_left₀ hd ht 2, sq_nonneg (a-c), sq_nonneg (a+c-b)]

private theorem scale_cube {r V ε : ℝ} (hr : 0 < r) (hl : r^2/2 ≤ V)
    (hb : V^2 = r * ε / 16) : (96*V)^3 ≤ 6912 * ε^2 := by
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hl
  have h : V^3 ≤ ε^2/128 := by
    apply le_of_mul_le_mul_left _ hv
    calc
      V * V^3 = (V^2)^2 := by ring
      _ = r^2/2 * (ε^2/128) := by rw [hb]; ring
      _ ≤ V * (ε^2/128) := mul_le_mul_of_nonneg_right hl (by positivity)
  linarith

/-- One scale works for every pair comparison with the same marginal law
and the same absolute error bound. The middle coupling is arbitrary.
The two side estimates use the independent product law, and the final
comparison only needs a triangle inequality for the three distances. -/
theorem adaptive {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < moment p r ∧ StrictMono (grade r) ∧
      (∀ X, grade r (-X) = -grade r X) ∧
      ∀ (μ X Y : κ → ℝ), (∀ i, 0 ≤ μ i) → (∑ i, μ i * |X i - Y i| ≤ ε) →
        ∀ d a b c : ℝ, 0 ≤ d → d ≤ a + b + c →
          a^2 ≤ side p r → b^2 ≤ middle μ X Y r → c^2 ≤ side p r →
          (d^2 / moment p r)^3 ≤ 6912 * ε^2 := by
  obtain ⟨r,hr,hb,hscale⟩ := choose_scale p hε he
  have hl := (moment_bound p hr.le hb).1
  have hv : 0 < moment p r := lt_of_lt_of_le (by positivity) hl
  refine ⟨r, hr, hb, hv, grade_strict hr, grade_odd hr.le, ?_⟩
  intro μ X Y hμ hε' d a b c hd ht ha hm hc
  have h : d^2 / moment p r ≤ 96 * moment p r := by
    rw [div_le_iff₀ hv]
    nlinarith [triangle hd ht, side_bound p hr.le, middle_bound hμ hr.le hε']
  exact (pow_le_pow_left₀ (by positivity) h 3).trans (scale_cube hr hl hscale)

end
end Graviterra.TailRepair

/-!
# First braid failure for the half-Cayley series

In a chain ordered from high to low, X is the lower Toeplitz operator
with first column (1,1,1/2,1/2,...) times the alternating sign diagonal.
A linear interchange of the two opposite coordinate flags is antidiagonal.
For lengths 1, 2, 3 there is such an involution Y satisfying XYX = YXY.
At length 4 the failure already follows from three coordinates in two
applications of the proposed relation.
-/
namespace Graviterra.HalfCayley

abbrev V₂ := ℚ × ℚ
abbrev V₃ := ℚ × ℚ × ℚ
abbrev V₄ := ℚ × ℚ × ℚ × ℚ

def X₂ (w : V₂) : V₂ := (w.1, w.1 - w.2)
def Y₂ (w : V₂) : V₂ := (-w.2, -w.1)
def X₃ (w : V₃) : V₃ := (w.1, w.1 - w.2.1, w.1/2 - w.2.1 + w.2.2)
def Y₃ (w : V₃) : V₃ := (2*w.2.2, w.2.1, w.1/2)

theorem braid₁ (w : ℚ) :
    id (id w) = w ∧ id (id (id w)) = id (id (id w)) := ⟨rfl,rfl⟩

theorem braid₂ (w : V₂) :
    X₂ (X₂ w) = w ∧ Y₂ (Y₂ w) = w ∧ X₂ (Y₂ (X₂ w)) = Y₂ (X₂ (Y₂ w)) := by
  rcases w with ⟨a,b⟩
  simp [X₂,Y₂]
  ring

theorem braid₃ (w : V₃) :
    X₃ (X₃ w) = w ∧ Y₃ (Y₃ w) = w ∧ X₃ (Y₃ (X₃ w)) = Y₃ (X₃ (Y₃ w)) := by
  rcases w with ⟨a,b,c⟩
  simp [X₃,Y₃]
  split_ands <;> ring

def X₄ (w : V₄) : V₄ :=
  (w.1, w.1 - w.2.1, w.1/2 - w.2.1 + w.2.2.1, w.1/2 - w.2.1/2 + w.2.2.1 - w.2.2.2)
def Y₄ (a b c d : ℚ) (w : V₄) : V₄ :=
  (a*w.2.2.2, b*w.2.2.1, c*w.2.1, d*w.1)

theorem involutive₄ (w : V₄) : X₄ (X₄ w) = w := by
  rcases w with ⟨a,b,c,d⟩
  simp [X₄]
  constructor <;> ring

theorem no_braid₄ {a b c d : ℚ} (ha : a ≠ 0) :
    ¬ (∀ w : V₄, X₄ (Y₄ a b c d (X₄ w)) = Y₄ a b c d (X₄ (Y₄ a b c d w))) := by
  intro h
  have h₂ := congrArg (fun v : V₄ => v.2.1) (h (1,0,0,0))
  have h₃ := congrArg (fun v : V₄ => v.2.2.1) (h (1,0,0,0))
  have h₄ := congrArg (fun v : V₄ => v.2.2.1) (h (0,1,0,0))
  simp [X₄,Y₄] at h₂ h₃ h₄
  exact ha (by linarith)

/-- Even the first two nonzero cuts of the third flag cannot be
preserved by an invertible exchange of the two original flags. -/
theorem no_exchange₄ {a b c d : ℚ} (ha : a ≠ 0)
    (h₁ : ∃ t : ℚ, Y₄ a b c d (1,1,1/2,1/2) = (t,t,t/2,t/2))
    (h₂ : ∃ t u : ℚ, Y₄ a b c d (0,1,1,1/2) = (t,t+u,t/2+u,t/2+u/2)) :
    False := by
  obtain ⟨t,ht⟩ := h₁
  obtain ⟨v,w,hw⟩ := h₂
  simp [Y₄] at ht hw
  exact ha (by linarith)

end Graviterra.HalfCayley

#print axioms Graviterra.TailRepair.adaptive
#print axioms Graviterra.HalfCayley.no_braid₄
#print axioms Graviterra.HalfCayley.no_exchange₄
