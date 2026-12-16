import TetraStereo.Combinatorics.UniversalTwistSigned

/-! # A unique maximizing direction and a small negative certificate -/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip
open scoped InnerProductSpace

variable {ι : Type} {axis : V} {U : ι → V} {x y i : ι} {d : V}

theorem Worst.obstruction (w : Worst U x y) (ne : axis ≠ 0)
    (norm : ∀ k, ‖U k‖ = 1) (orth : ∀ k, ⟪axis,U k⟫_ℝ = 0)
    (bad : signed ⟪U x,U i⟫_ℝ + signed ⟪U y,U i⟫_ℝ ≤ 0) (q : ℝ) :
    ¬ Align axis ![U x,U y,U i] q := by
  intro h
  have t : Triple (U x) (U y) (U i) :=
    h.triple ne (by intro j; fin_cases j <;> apply norm)
      (by intro j; fin_cases j <;> apply orth) 0 1 2
  exact bad.not_gt ((signed_add ..).mpr (w.one_positive ne norm orth i t))

def At (axis : V) (U : ι → V) (q : ℝ) (d : V) : Prop :=
  ⟪axis,d⟫_ℝ = 0 ∧ ‖d‖ = 1 ∧ ∀ k, 0 < ⟪d,U k⟫_ℝ ∧ q ≤ ⟪d,U k⟫_ℝ^2

theorem bisector_unique (norm : ∀ k, ‖U k‖ = 1)
    (h : At axis U ((1+⟪U x,U y⟫_ℝ)/2) d) : d = unit (U x+U y) := by
  obtain ⟨_,nd,p⟩ := h
  have t : ‖U x+U y‖^2 = 2*(1+⟪U x,U y⟫_ℝ) := by
    rw [norm_add_sq_real,norm,norm]; ring
  have lo (k) : ‖U x+U y‖ ≤ 2*⟪d,U k⟫_ℝ := by
    by_contra! lt
    linarith only [pow_lt_pow_left₀ lt (show 0 ≤ 2*⟪d,U k⟫_ℝ from
      mul_nonneg (by norm_num) (p k).1.le) (by decide : 2 ≠ 0),t,(p k).2]
  have eq : ⟪d,U x+U y⟫_ℝ = ‖U x+U y‖ := by
    refine le_antisymm (by simpa [nd] using real_inner_le_norm d (U x+U y)) ?_
    rw [inner_add_right]
    linarith only [lo x,lo y]
  have pos : 0 < ‖U x+U y‖ := by rw [← eq,inner_add_right]; exact add_pos (p x).1 (p y).1
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h : ‖d-unit (U x+U y)‖^2 = 0 := by
    rw [norm_sub_sq_real,nd,normUnit (norm_pos_iff.mp pos),unit,real_inner_smul_right,eq,
      inv_mul_cancel₀ pos.ne']
    norm_num
  exact sq_eq_zero_iff.mp h

theorem Worst.center [Fintype ι] [Nonempty ι] (w : Worst U x y) (ne : axis ≠ 0)
    (norm : ∀ k, ‖U k‖ = 1) (orth : ∀ k, ⟪axis,U k⟫_ℝ = 0)
    (s : Support axis U) :
    At axis U ((1+⟪U x,U y⟫_ℝ)/2) (unit (U x+U y)) ∧
      IsGreatest {q | Align axis U q} ((1+⟪U x,U y⟫_ℝ)/2) := by
  obtain ⟨a,b,h⟩ := s.optimum ne norm orth
  have g := h.weaken (a:=(1+⟪U x,U y⟫_ℝ)/2) (by linarith only [w a b])
  refine ⟨?_,g,?_⟩
  · obtain ⟨u,p⟩ := g
    exact (bisector_unique (x:=x) (y:=y) (axis:=axis) norm p) ▸ p
  intro q hq
  change Align axis U q at hq
  linarith only [(hq.pairs norm x y).2]

assert_kernel_only Worst.obstruction
assert_kernel_only bisector_unique
assert_kernel_only Worst.center
end TetraStereo.Combinatorics.Universal.Twist
