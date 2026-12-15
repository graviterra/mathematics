import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-!
# Exact decoding of an odd divisor (arithmetic note 01)

Only the first reciprocal floor is essential. Any positive number of
terms in the bitwise OR works, at any scale M > N. The argument bounds
the entire OR by the geometric sum without locating its highest bit.
-/

namespace ArithmeticReconstruction.Signature

def word (M d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => M / d ||| word (M / d) d k

/-- The positions set in the word are the union of the individual bit sets. -/
theorem digit (M d k i : ℕ) : (word M d k).testBit i = true ↔
    ∃ h : ℕ, h < k ∧ (M / d^(h+1)).testBit i = true := by
  induction k generalizing M with
  | zero => simp [word]
  | succ k ih =>
    rw [word, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (he | ⟨h,hh,he⟩)
      · exact ⟨0,Nat.succ_pos _,by simpa using he⟩
      · rw [Nat.div_div_eq_div_mul, ← pow_succ'] at he
        exact ⟨h+1,Nat.succ_lt_succ hh,he⟩
    · rintro ⟨_ | h,hh,he⟩
      · exact Or.inl (by simpa using he)
      · exact Or.inr ⟨h, Nat.lt_of_succ_lt_succ hh, by
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          exact he⟩

theorem or_bound (x y : ℕ) : x ||| y ≤ x+y := by
  by_cases h : x + y = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    decide
  have low : (x ||| y) % 2 ≤ x%2 + y%2 := by
    rw [show (2 : ℕ) = 2^1 from rfl, Nat.or_mod_two_pow, pow_one]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> rw [hx,hy] <;> decide
  have high := or_bound (x/2) (y/2)
  rw [← Nat.or_div_two] at high
  omega
termination_by x + y
decreasing_by omega

variable {M d N D : ℕ}

theorem geometric (hd : 1 < d) (M k : ℕ) : (d-1) * word M d k ≤ M := by
  induction k generalizing M with
  | zero => simp [word]
  | succ k ih =>
    rw [word]
    apply (Nat.mul_le_mul_left (d-1) (or_bound _ _)).trans
    rw [mul_add]
    have hc := Nat.div_mul_le_self M d
    have he : d-1+1 = d := by omega
    calc
      _ ≤ (d-1) * (M/d) + M/d := Nat.add_le_add_left (ih _) _
      _ = (M/d) * d := by rw [← add_one_mul, he, mul_comm]
      _ ≤ M := hc

theorem small (h : M < d) (k : ℕ) : word M d k = 0 := by
  induction k generalizing M with
  | zero => rfl
  | succ k ih =>
    rw [word, Nat.div_eq_of_lt h, ih (show 0 < d by omega)]
    rfl

/-- Least odd integer whose product with D+1 is at least M, for positive M. -/
def lower (M D : ℕ) : ℕ := 2 * (((M-1)/(D+1) + 1)/2) + 1

def cofactor (N M D : ℕ) : ℕ := (N*D + M - 1)/M

def decode (N M D : ℕ) : ℕ := max (lower M D) (N / cofactor N M D)

theorem first_bound (hp : 0 < M) (ho : d % 2 = 1) (ha : M < d*(D+1)) :
    lower M D ≤ d := by
  have hx : (M-1)/(D+1) < d := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  unfold lower
  omega

theorem first_exact (hp : 0 < M) (ho : d % 2 = 1) (ha : M < d*(D+1))
    (hd : 1 < d) (hb : (d-1)*D ≤ M) (hc : d ≤ D) : lower M D = d := by
  have h := first_bound hp ho ha
  have he : (d-2)*(D+1) < M := by
    have hh : d-1 = d-2 + 1 := by omega
    rw [hh,add_mul,one_mul] at hb
    rw [mul_add,mul_one]
    omega
  have hx := (Nat.le_div_iff_mul_le (show 0 < D+1 by omega)).mpr
    (show (d-2)*(D+1) ≤ M-1 by omega)
  unfold lower at *
  omega

theorem cofactor_bound {q : ℕ} (hq : 0 < q) (hm : d*q < M) (ha : M < d*(D+1)) :
    q ≤ cofactor (d*q) M D := by
  have ht := Nat.mul_lt_mul_of_pos_left ha hq
  rw [show q*(d*(D+1)) = d*q*D + d*q by ring] at ht
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

theorem cofactor_exact {q : ℕ} (hq : 0 < q) (hm : d*q < M)
    (ha : M < d*(D+1)) (he : D = M / d) : cofactor (d*q) M D = q := by
  apply Nat.le_antisymm _ (cofactor_bound hq hm ha)
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  have ht : d*q*D ≤ q*M := by
    rw [he,show d*q*(M/d) = q*(M/d*d) by ring]
    exact Nat.mul_le_mul_left q (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul]
  omega

/-- The decoder works at every scale strictly larger than the modulus. -/
theorem exact_word (hd : 1 < d) (ho : d % 2 = 1) (hdn : d ∣ N)
    (hp : 0 < N) (hm : N < M) (k : ℕ) : decode N M (word M d (k+1)) = d := by
  obtain ⟨q,rfl⟩ := hdn
  have hq : 0 < q := Nat.pos_of_mul_pos_left hp
  let D := word M d (k+1)
  have hlo : M/d ≤ D := Nat.left_le_or
  have ha : M < d*(D+1) := (Nat.lt_mul_div_succ M (by omega : 0 < d)).trans_le
    (Nat.mul_le_mul_left d (Nat.add_le_add_right hlo 1))
  have a := first_bound (by omega : 0 < M) ho ha
  have b : d*q / cofactor (d*q) M D ≤ d :=
    (Nat.div_le_div_left (cofactor_bound hq hm ha) hq).trans_eq (Nat.mul_div_cancel d hq)
  change max (lower M D) (d*q / cofactor (d*q) M D) = d
  by_cases h : M < d*d
  · have he : D = M/d := by
      have hx := (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mpr h
      simp [D, word, small hx]
    rw [cofactor_exact hq hm ha he, Nat.mul_div_cancel _ hq, max_eq_right a]
  · have hD : d ≤ D := ((Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)).trans hlo
    rw [first_exact (by omega) ho ha hd (geometric hd _ _) hD, max_eq_left b]

/-- The two possible signature lengths may even differ. -/
theorem injective {e : ℕ} (hd : 1 < d) (ho : d % 2 = 1) (hdn : d ∣ N)
    (he : 1 < e) (hu : e % 2 = 1) (hen : e ∣ N)
    (hp : 0 < N) (hm : N < M) (k l : ℕ)
    (hw : word M d (k+1) = word M e (l+1)) : d = e := by
  exact (exact_word hd ho hdn hp hm k).symm.trans
    ((congrArg (decode N M) hw).trans (exact_word he hu hen hp hm l))

/-- Zero-based indexing. Position j is coefficient C_(j+1) of note 01. -/
def coefficient (j : ℕ) : ℕ := Nat.choose (2^j + 2^j) (2^j)

theorem carry_digit (i j r : ℕ) (hr : 0 < r) :
    (2^(j+1+i) / r).testBit i = true ↔ r ≤ 2^j % r + 2^j % r := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.div_div_eq_div_mul,
    mul_comm r, ← Nat.div_div_eq_div_mul, pow_add, Nat.mul_div_cancel _ (by positivity),
    pow_succ, mul_two, Nat.add_div hr]
  split <;> omega

/-- Kummer's carry theorem identifies every actual divisibility bit. -/
theorem divisibility {p b i j : ℕ} (hp : p.Prime) (hb : b = j+1+i) :
    p ∣ coefficient j ↔ (word (2^b) p b).testBit i = true := by
  subst b
  have high : Nat.log p (2^j + 2^j) < (j+1+i)+1 := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [← mul_two, ← pow_succ]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j+1 < (j+1+i)+1)).trans_le
      (Nat.pow_le_pow_left hp.two_le _)
  rw [coefficient, hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero (Nat.le_add_right _ _)),
    Nat.factorization_choose' hp high, digit]
  change 0 < _ ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hl, he⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hl
    obtain _ | h := a
    · omega
    exact ⟨h,by omega,(carry_digit i j _ (pow_pos hp.pos _)).mpr he⟩
  · rintro ⟨h,hh,he⟩
    exact ⟨h+1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      (carry_digit i j _ (pow_pos hp.pos _)).mp he⟩⟩

/-- An exclusive position reads the whole signature of the prime on the other side. -/
theorem exclusive_row {p q i j : ℕ} (hq : q.Prime)
    (h : p ∣ coefficient i) (hn : ¬ q ∣ coefficient i) :
    p*q ∣ coefficient i * coefficient j ↔ q ∣ coefficient j := by
  exact ⟨fun ht => (hq.dvd_mul.mp (dvd_of_mul_left_dvd ht)).resolve_left hn,
    fun hj => Nat.mul_dvd_mul h hj⟩

/-- Pack the low n bits of the response function, little-endian. -/
def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n ||| (if f n then 2^n else 0)

theorem pack_bit (f : ℕ → Bool) (n i : ℕ) :
    (pack f n).testBit i = true ↔ i < n ∧ f i = true := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.testBit_or, Bool.or_eq_true, ih]
    split <;> rename_i hf
    · rw [Nat.testBit_two_pow, decide_eq_true_eq]
      by_cases he : n = i
      · subst n
        simp [hf]
      · simp [he, show i < n+1 ↔ i < n by omega]
    · by_cases he : n = i
      · subst n
        simp [hf]
      · simp [show i < n+1 ↔ i < n by omega]

/-- Recover the prime whose single-coefficient divisibility answers are supplied. -/
theorem read_prime {p b : ℕ} (hp : p.Prime) (ho : p%2=1) (hn : p ∣ N)
    (hN : 0 < N) (hm : N < 2^b) (f : ℕ → Bool)
    (hf : ∀ j < b, f j = true ↔ p ∣ coefficient j) :
    decode N (2^b) (pack (fun i => f (b-1-i)) b) = p := by
  have eq : pack (fun i => f (b-1-i)) b = word (2^b) p b := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [pack_bit]
    by_cases hi : i < b
    · rw [and_iff_right hi, hf _ (by omega), divisibility (i := i) (b := b) hp (by omega)]
    · have hw := geometric hp.one_lt (2^b) b
      have h2 : 2 ≤ p-1 := by have := hp.two_le; omega
      have hl := (Nat.mul_le_mul_right (word (2^b) p b) h2).trans hw
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ i by omega)
      have hpos : 0 < 2^b := by positivity
      rw [Nat.testBit_lt_two_pow (by omega : word (2^b) p b < 2^i)]
      simp [hi]
  rw [eq]
  cases b with
  | zero => simp at hm; omega
  | succ k => exact exact_word hp.one_lt ho hn hN hm k

/-- Read a row of two-coefficient answers at a fixed modulus. -/
def candidate (N b i : ℕ) : ℕ :=
  decode N (2^b) (pack (fun t => decide (N ∣ coefficient i * coefficient (b-1-t))) b)

/-- At least one of b rows decodes to a prime divisor. Indices here run from 0 to b−1. -/
theorem one_row {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpo : p%2=1) (hqo : q%2=1)
    (hne : p ≠ q) (hm : p*q < 2^b) :
    ∃ i < b, candidate (p*q) b i = p ∨ candidate (p*q) b i = q := by
  have hN := Nat.mul_pos hp.pos hq.pos
  have hl : p ∣ p*q := dvd_mul_right _ _
  have hr : q ∣ p*q := dvd_mul_left _ _
  have diff : ∃ i < b, ¬ (p ∣ coefficient i ↔ q ∣ coefficient i) := by
    by_contra! he
    let f := fun j => decide (p ∣ coefficient j)
    exact hne ((read_prime hp hpo hl hN hm f (fun _ _ => decide_eq_true_eq.to_iff)).symm.trans
      (read_prime hq hqo hr hN hm f (fun j hj => decide_eq_true_eq.to_iff.trans (he j hj))))
  obtain ⟨i, hi, hd⟩ := diff
  let f := fun j => decide (p*q ∣ coefficient i * coefficient j)
  refine ⟨i,hi,?_⟩
  by_cases hx : p ∣ coefficient i
  · have hy : ¬ q ∣ coefficient i := fun e => hd (iff_of_true hx e)
    exact Or.inr (read_prime hq hqo hr hN hm f fun j _ =>
      decide_eq_true_eq.to_iff.trans (exclusive_row hq hx hy))
  · have hy : q ∣ coefficient i := by
      by_contra hn
      exact hd (iff_of_false hx hn)
    apply Or.inl
    apply read_prime hp hpo hl hN hm f
    intro j _
    simp only [f, decide_eq_true_eq, mul_comm p q]
    exact exclusive_row hp hy hx

assert_kernel_only pack_bit
assert_kernel_only read_prime
assert_kernel_only one_row

assert_kernel_only carry_digit
assert_kernel_only divisibility
assert_kernel_only exclusive_row

assert_kernel_only digit
assert_kernel_only or_bound
assert_kernel_only geometric
assert_kernel_only cofactor_exact
assert_kernel_only exact_word
assert_kernel_only injective

end ArithmeticReconstruction.Signature
