import TetraStereo.Combinatorics.Selector
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The dyadic iteration and cancellation of two controls. The abstract
input consists only of the finite equal-block diagrams from the note,
together with metric, pairing and Gaussian laws. -/
namespace Graviterra.Selector
open Real Graviterra.Median
noncomputable section
variable {F : Type*} (G : Geometry F)

/-- Uniform experiments on one finite ladder of widths up to 2^k. -/
structure Ladder (q k : ℕ) where
  A : F
  B : F
  W : ℕ → F
  start : G.d A (W 0) = 1
  step : ∀ j, j < k → Split G q ((2:ℝ)^j) A (W j) (W (j+1))
  finish : G.d (W k) B ^ 2 = 1/(2:ℝ)^k

/-- X and Y disagree only when both uniform controls read zero.
xp,yp are the joins with the first control, xq,yq with the other.
Each comparison uses an auxiliary third bit as an intermediate point. -/
structure Controls (a b : F) where
  X : F
  Y : F
  T : F
  xp : F
  yp : F
  xq : F
  yq : F
  p : F
  r : F
  p₁ : G.d xp p = G.d a b
  p₂ : G.d p yp = G.d a b
  r₁ : G.d xq r = G.d a b
  r₂ : G.d r yq = G.d a b
  sumX : G.add xp xq = G.add X T
  sumY : G.add yp yq = G.add Y T
  shift : G.d (G.add X T) (G.add Y T) = G.d X Y

variable {G} {k q : ℕ}

theorem cancel {a b : F} (c : Controls G a b) :
    G.d c.X c.Y ≤ 4 * G.d a b := by
  have p := G.tri c.xp c.p c.yp
  have r := G.tri c.xq c.r c.yq
  have s := G.lipschitz c.xp c.xq c.yp c.yq
  rw [c.p₁,c.p₂] at p
  rw [c.r₁,c.r₂] at r
  rw [c.sumX,c.sumY,c.shift] at s
  linarith

theorem iterate (l : Ladder G q k) (hq : 0 < (q : ℝ)) {h : ℝ}
    (hh : (q : ℝ)*h^2 = 1) (hn : 0 ≤ h) (j : ℕ) (hj : j ≤ k) :
    (2:ℝ)^j * G.d l.A (l.W j)^2 ≤ (1 + 2*((2:ℝ)^j-1)*h)^2 := by
  induction j with
  | zero => simp [l.start]
  | succ j ih =>
    have hm : 1 ≤ 1 + 2*((2:ℝ)^j-1)*h := by
      have p := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p)) hn)
    have v := doubling (l.step j hj) (by positivity) hq hh hn hm (ih (by omega))
    rw [pow_succ',show 1 + 2*(2*(2:ℝ)^j-1)*h = 2*(1+2*(2^j-1)*h)-1+2*h by ring]
    exact v

theorem bound (l : Ladder G ((2^k)^2) k) (c : Controls G l.A l.B) :
    (2:ℝ)^k * G.d c.X c.Y ^ 2 ≤ 256 := by
  let t := (2:ℝ)^k
  have ht : 0 < t := by unfold t; positivity
  have hq : 0 < (((2^k)^2 : ℕ) : ℝ) := by positivity
  have hh : (((2^k)^2 : ℕ) : ℝ) * (1/t)^2 = 1 := by
    push_cast
    change t^2 * (1/t)^2 = 1
    field_simp
  have v := iterate l hq hh (by positivity) k le_rfl
  have lim : 1+2*(t-1)*(1/t) ≤ 3 := by field_simp; linarith
  have lo : 0 ≤ 1+2*(t-1)*(1/t) := by
    have p : 1 ≤ t := one_le_pow₀ (by norm_num)
    exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p)) (by positivity))
  have val : t * G.d l.A (l.W k)^2 ≤ 9 := by
    apply v.trans
    nlinarith [mul_self_le_mul_self lo lim]
  have f : t * G.d (l.W k) l.B ^ 2 = 1 := by
    rw [l.finish]
    change t*(1/t) = 1
    field_simp
  let u := √t
  have un : 0 ≤ u := Real.sqrt_nonneg _
  have us : u^2 = t := Real.sq_sqrt ht.le
  have first : u * G.d l.A (l.W k) ≤ 3 := by
    have h : (u * G.d l.A (l.W k))^2 ≤ 9 := by rw [mul_pow,us]; exact val
    nlinarith
  have last : u * G.d (l.W k) l.B ≤ 1 := by
    have h : (u * G.d (l.W k) l.B)^2 = 1 := by rw [mul_pow,us]; exact f
    nlinarith
  have z := mul_le_mul_of_nonneg_left (G.tri l.A (l.W k) l.B) un
  have w := mul_le_mul_of_nonneg_left (cancel c) un
  have small : u * G.d c.X c.Y ≤ 16 := by linarith
  have fin := mul_self_le_mul_self (mul_nonneg un (G.nn c.X c.Y)) small
  rw [← sq, mul_pow, us] at fin
  exact fin.trans_eq (by norm_num)

/-- Each experiment uses q=4^k labels per control, so the mismatch
probability is 1/16^k. -/
def mismatch (k : ℕ) : ℚ := 1 / (16:ℚ)^k

theorem allowed {k : ℕ} (hk : 0 < k) : domain (mismatch k) := by
  unfold mismatch domain
  have p : (2:ℚ) ≤ 16^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℚ) ≤ 16 by norm_num) (n := j)]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) p⟩

structure Experiments (G : Geometry F) (s : Data) where
  run : ∀ k : ℕ, 0 < k → Ladder G ((2^k)^2) k
  both : ∀ k hk, Controls G (run k hk).A (run k hk).B
  read : ∀ k hk, s.dist (mismatch k) = G.d (both k hk).X (both k hk).Y

theorem automatic {s : Data} (p : Experiments G s) : sharp s ∧ smallChanges s := by
  suffices h : smallChanges s from ⟨(criterion s).mpr h,h⟩
  intro ε pos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1024/ε^2) (show (1:ℝ) < 2 by norm_num)
  let k := n+1
  have hk : 0 < k := by unfold k; omega
  have large : 1024 < (2:ℝ)^k * ε^2 := by
    have a := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn
    unfold k
    rw [pow_succ]
    linarith
  have test := bound (p.run k hk) (p.both k hk)
  rw [← p.read k hk] at test
  have w : (2 * s.dist (mismatch k))^2 < ε^2 := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^k)).mp
    linarith only [large,test]
  have b : 2 * s.dist (mismatch k) < ε := by
    by_contra! v
    nlinarith [mul_self_le_mul_self pos.le v]
  refine ⟨mismatch k,(allowed hk).1,?_⟩
  intro r hr small
  exact (s.compare r _ hr (allowed hk) (by linarith [hr.1])).trans_lt b

end
end Graviterra.Selector
#print axioms Graviterra.Selector.cancel
#print axioms Graviterra.Selector.iterate
#print axioms Graviterra.Selector.bound
#print axioms Graviterra.Selector.allowed
#print axioms Graviterra.Selector.automatic
