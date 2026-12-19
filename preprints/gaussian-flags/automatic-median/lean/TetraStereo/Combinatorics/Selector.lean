import TetraStereo.Combinatorics.Median
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring

/-! Automatic median continuity. Inputs are the flag metric laws and the
finite diagrams made from equal blocks in the accompanying note. No
continuity, unequal partitions or small-distance estimates are inputs. -/
namespace Graviterra.Selector
open Real Graviterra.Median
noncomputable section

structure Geometry (F : Type*) where
  d : F → F → ℝ
  pair : F → F → ℝ
  mid : F → F → F
  add : F → F → F
  total : ∀ {q : ℕ}, (Fin q → F) → F
  nn : ∀ a b, 0 ≤ d a b
  sym : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c
  polar : ∀ a b, d a b ^ 2 = pair a a + pair b b - 2 * pair a b
  super : ∀ {q : ℕ} (z : F) (v : Fin q → F), ∑ i, pair z (v i) ≤ pair z (total v)
  cat : ∀ z x y, d z (mid x y) ^ 2 ≤
    (d z x ^ 2 + d z y ^ 2) / 2 - d x y ^ 2 / 4
  lipschitz : ∀ x y u v, d (add x y) (add u v) ≤ d x u + d y v

variable {F : Type*} (G : Geometry F)

/-- Base information b, block size t. W reads a fixed block and V
reads the block selected by the context. Both scale it by 1/t.
The copies are in a separate experiment with q disjoint blocks. -/
structure Split (q : ℕ) (t : ℝ) (A W N : F) where
  V : F
  b : ℝ
  selector : F
  copies : Fin q → F
  ww : G.pair W W = b + 1/t
  vv : G.pair V V = b + 1/t
  same : ∀ i, G.pair selector (copies i) = G.pair V W
  chain : G.pair selector (G.total copies) = q*b + 1/t
  swap : G.d A V = G.d A W
  fixed : G.d N W ^ 2 = 1/(2*t)
  switched : G.d N V ^ 2 = 1/(2*t)

variable {G} {q : ℕ} {t h : ℝ} {A W N : F}

theorem separation (s : Split G q t A W N) (ht : 0 < t) (hq : 0 < (q : ℝ))
    (hh : (q : ℝ)*h^2 = 1) :
    1 - h^2 ≤ t * G.d s.V W ^ 2 / 2 := by
  have a := G.super s.selector s.copies
  simp only [s.same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    s.chain] at a
  rw [G.polar, s.vv, s.ww]
  apply (mul_le_mul_iff_right₀ hq).mp
  have b := mul_le_mul_of_nonneg_left a ht.le
  rw [mul_add, mul_one_div, div_self ht.ne'] at b
  have z : t*(1/t) = 1 := by field_simp
  linarith only [b, hh, congrArg (fun u : ℝ => (q : ℝ)*u) z]

lemma two_estimates (s : Split G q t A W N) (ht : 0 < t) (hq : 0 < (q : ℝ))
    (hh : (q : ℝ)*h^2 = 1) :
    let m := G.mid s.V W
    2*t*G.d A m ^ 2 ≤ 2*t*G.d A W ^ 2 - 1 + h^2 ∧
    2*t*G.d N m ^ 2 ≤ h^2 := by
  have a := mul_le_mul_of_nonneg_left (G.cat A s.V W) ht.le
  have n := mul_le_mul_of_nonneg_left (G.cat N s.V W) ht.le
  rw [s.swap] at a
  rw [s.switched,s.fixed] at n
  have z : t*(1/(2*t)) = 1/2 := by field_simp
  have l := separation s ht hq hh
  dsimp only
  constructor <;> linarith only [a,n,z,l]

private lemma unsquare {x y : ℝ} (pos : 0 ≤ y) (sq : x^2 ≤ y^2) : x ≤ y := by
  by_contra! g
  nlinarith [mul_pos (sub_pos.mpr g) (by linarith : 0 < x+y)]

theorem doubling (s : Split G q t A W N) (ht : 0 < t) (hq : 0 < (q : ℝ))
    (hh : (q : ℝ)*h^2 = 1) (hn : 0 ≤ h)
    {M : ℝ} (hm : 1 ≤ M) (r : t*G.d A W ^ 2 ≤ M^2) :
    (2*t)*G.d A N ^ 2 ≤ (2*M-1+2*h)^2 := by
  let m := G.mid s.V W
  let u := √(2*t)
  have un : 0 ≤ u := by unfold u; positivity
  have us : u^2 = 2*t := Real.sq_sqrt (by positivity)
  obtain ⟨a,n⟩ := two_estimates s ht hq hh
  have first : u*G.d A m ≤ 2*M-1+h := by
    apply unsquare (by linarith)
    rw [mul_pow,us]
    unfold m
    nlinarith only [a,r,sq_nonneg (M-1),mul_nonneg hn (show 0 ≤ 2*M-1 by linarith)]
  have second : u*G.d N m ≤ h := by
    apply unsquare hn
    rw [mul_pow,us]
    exact n
  have tr := mul_le_mul_of_nonneg_left (G.tri A m N) un
  rw [G.sym m N] at tr
  have small : u*G.d A N ≤ 2*M-1+2*h := by linarith
  have v := mul_self_le_mul_self (mul_nonneg un (G.nn A N)) small
  rw [← sq, ← sq, mul_pow, us] at v
  exact v

end
end Graviterra.Selector
#print axioms Graviterra.Selector.separation
#print axioms Graviterra.Selector.doubling
