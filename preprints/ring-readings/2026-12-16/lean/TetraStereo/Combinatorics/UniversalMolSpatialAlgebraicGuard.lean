import TetraStereo.Combinatorics.UniversalSyntax
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Defs

/-! # Exact algebraic readings with rational polynomial guards

The annihilating polynomial narrows a reading to finitely many real
values. Two strict rational cuts then select the intended value,
even if other real roots of the polynomial are present. No additional
variables or irrational literals are needed. This is expressibility,
with no runtime bound for obtaining the polynomial or isolating cuts.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open Universal Polynomial

variable {α : Type}

private theorem power_expr (e : Expr α) (n : ℕ) :
    ∃ f : Expr α, ∀ ρ, f.eval ρ = e.eval ρ ^ n := by
  induction n with
  | zero => exact ⟨1,fun ρ => by simp⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨f * e,fun ρ => by rw [Expr.eval_mul,hf,pow_succ]⟩

theorem polynomial_expr (e : Expr α) (p : Polynomial ℚ) :
    ∃ f : Expr α, ∀ ρ, f.eval ρ = aeval (e.eval ρ) p := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih jh =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := jh
    exact ⟨f + g,fun ρ => by rw [Expr.eval_add,hf,hg,map_add]⟩
  | monomial n q =>
    obtain ⟨f,hf⟩ := power_expr e n
    refine ⟨Expr.rat q * f,fun ρ => ?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,Expr.eval_mul,hf]
    rfl

theorem alg_guard (e : Universal.Expr α) {d : ℝ} (h : IsAlgebraic ℚ d) :
    ∃ (g : Universal.Formula α) (S : Set ℝ), S.Finite ∧
      (∀ ρ, e.eval ρ = d → g.Holds ρ) ∧ (∀ ρ, g.Holds ρ → e.eval ρ ∈ S) := by
  obtain ⟨p,ne,root⟩ := h
  obtain ⟨f,hf⟩ := polynomial_expr e p
  have iff (ρ : α → ℝ) : (Formula.eq f 0).Holds ρ ↔ e.eval ρ ∈ p.rootSet ℝ := by
    simp [hf,mem_rootSet_of_ne ne]
  refine ⟨.eq f 0,p.rootSet ℝ,p.rootSet_finite ℝ,?_,fun ρ => (iff ρ).mp⟩
  intro ρ hd
  exact (iff ρ).mpr (hd.symm ▸ (mem_rootSet_of_ne ne).mpr root)

theorem rational_cuts (d : ℝ) {S : Set ℝ} (finite : S.Finite) :
    ∃ a b : ℚ, (a:ℝ) < d ∧ d < (b:ℝ) ∧
      ∀ x ∈ S, (a:ℝ) < x → x < (b:ℝ) → x = d := by
  induction S, finite using Set.Finite.induction_on with
  | empty =>
    obtain ⟨a,_,ha⟩ := exists_rat_btwn (show d-1 < d by linarith)
    obtain ⟨b,hb,_⟩ := exists_rat_btwn (show d < d+1 by linarith)
    exact ⟨a,b,ha,hb,by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨a,b,ha,hb,inside⟩ := ih
    rcases lt_trichotomy x d with lt|eq|gt
    · obtain ⟨u,lo,hi⟩ := exists_rat_btwn (max_lt ha lt)
      obtain ⟨au,xu⟩ := max_lt_iff.mp lo
      refine ⟨u,b,hi,hb,?_⟩
      rintro y (rfl|hy) left right
      · exact (xu.not_ge left.le).elim
      exact inside y hy (au.trans left) right
    · refine ⟨a,b,ha,hb,?_⟩
      rintro y (rfl|hy) left right
      · exact eq
      exact inside y hy left right
    obtain ⟨v,lo,hi⟩ := exists_rat_btwn (lt_min hb gt)
    obtain ⟨vb,vx⟩ := lt_min_iff.mp hi
    refine ⟨a,v,ha,lo,?_⟩
    rintro y (rfl|hy) left right
    · exact (vx.not_ge right.le).elim
    exact inside y hy left (right.trans vb)

theorem alg_exact (e : Universal.Expr α) {d : ℝ} (h : IsAlgebraic ℚ d) :
    ∃ g : Universal.Formula α, ∀ ρ, g.Holds ρ ↔ e.eval ρ = d := by
  obtain ⟨g,S,fin,accept,sound⟩ := alg_guard e h
  obtain ⟨a,b,ha,hb,cuts⟩ := rational_cuts d fin
  refine ⟨g.and ((Formula.lt (.rat a) e).and (.lt e (.rat b))),fun ρ => ?_⟩
  simp only [Formula.Holds,Expr.eval]
  constructor
  · rintro ⟨ok,l,r⟩
    exact cuts _ (sound ρ ok) l r
  intro hd
  exact ⟨accept ρ hd,hd.symm ▸ ha,hd.symm ▸ hb⟩

assert_kernel_only polynomial_expr
assert_kernel_only alg_guard
assert_kernel_only rational_cuts
assert_kernel_only alg_exact
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
