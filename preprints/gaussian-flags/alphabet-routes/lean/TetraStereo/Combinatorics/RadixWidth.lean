import TetraStereo.Combinatorics.RadixClock
import Mathlib.Data.Nat.Factorization.Induction

/-! # Exact multiplication of alphabet sizes inside one bit budget

Use the synchronized budget only on primes. Reading composite alphabets
by the prime list buys exact product compatibility at every stage, while
the size of the binary block divided by the true word count tends to one.
-/
namespace Graviterra.Radix.Clock
open Filter Topology Real
noncomputable section
variable (c : Clock)

def width (k d : ℕ) := (d.primeFactorsList.map (c.digits k)).sum

theorem one (k : ℕ) : c.width k 1 = 0 := by simp [width]

theorem prime (k : ℕ) {p : ℕ} (hp : p.Prime) : c.width k p = c.digits k p := by
  simp [width,Nat.primeFactorsList_prime hp]

theorem two (k : ℕ) : c.width k 2 = c.n k := by
  rw [c.prime k Nat.prime_two,c.binary]

theorem mul (k : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    c.width k (a*b) = c.width k a + c.width k b := by
  unfold width
  rw [((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map (c.digits k)).sum_eq,
      List.map_append,List.sum_append]

theorem discrepancy (d : ℕ) (hd : 0 < d) :
    Tendsto (fun k => (c.width k d : ℝ) - c.n k * rate d) atTop (𝓝 0) := by
  induction d using Nat.recOnMul with
  | zero => exact absurd hd (by simp)
  | one => simp [one,rate]
  | prime p hp =>
    simp_rw [c.prime _ hp]
    exact c.exactRate p hd
  | mul a b ih jh =>
    have ha : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at hd
    have hb : 0 < b := Nat.pos_of_ne_zero fun e => by simp [e] at hd
    have hr : rate (a*b) = rate a + rate b := by
      unfold rate
      rw [Nat.cast_mul,log_mul (by positivity) (by positivity),add_div]
    have t := (ih ha).add (jh hb)
    rw [add_zero] at t
    apply t.congr'
    refine Eventually.of_forall fun k => ?_
    dsimp only
    rw [c.mul k ha hb, Nat.cast_add,hr]
    ring

theorem ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun k => (2 : ℝ)^c.width k d / (d : ℝ)^c.n k) atTop (𝓝 1) := by
  have t := ((c.discrepancy d hd).mul_const (log 2)).rexp
  rw [zero_mul,exp_zero] at t
  apply t.congr'
  refine Eventually.of_forall fun k => ?_
  have h := (log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  dsimp only
  rw [sub_mul, rate, mul_assoc (c.n k : ℝ), div_mul_cancel₀ _ h, exp_sub,
    exp_nat_mul, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2),
    exp_log (by exact_mod_cast hd : (0 : ℝ) < d)]

#print axioms two
#print axioms mul
#print axioms discrepancy
#print axioms ratio
end
end Graviterra.Radix.Clock
