import TetraStereo.Combinatorics.UniversalRecoverDistanceTop

/-!
# Exact recovery of the word versus its latent prime period

With at least two prime divisors, q the largest, the minimum distance
between distinct words is n/q. The period classes are farther apart.
-/

namespace TetraStereo.Combinatorics.Universal.Recover
open Finset

variable {n p q r s : ℕ} {x y : ℕ → Bool}

theorem within_block (hx : Word p x) (hy : Word p y) (ne : x ≠ y) (pn : p ∣ n) :
    n / p ≤ mismatch n x y := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have m : 0 < mismatch p x y := by
    rw [mismatch,card_pos]
    refine ⟨i%p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by have := hx.large; omega)),?_⟩⟩
    rwa [← hx.1,← hy.1]
  have t := mismatch_repeat hx hy dvd_rfl dvd_rfl (n/p)
  rw [Nat.div_mul_cancel pn] at t
  rw [t]
  exact Nat.le_mul_of_pos_right _ m

theorem gap_repeats (cop : p.Coprime q) (hp : p ∣ n) (hq : q ∣ n)
    (lp : 2 ≤ p) (lq : 2 ≤ q) : n / p ≤ gap n p q := by
  have t := Nat.div_mul_cancel (cop.mul_dvd_of_dvd_of_dvd hp hq)
  have e : n / p = n / (p*q) * q := by
    refine Nat.div_eq_of_eq_mul_left (by omega) ?_
    rw [Nat.mul_assoc,Nat.mul_comm q p,t]
  rw [e,gap]
  exact Nat.mul_le_mul_left _ (by omega)

theorem TopPair.separate_words (top : TopPair n p q) (hx : PrimeWord n r x)
    (hy : PrimeWord n s y) (ne : x ≠ y) : n/q ≤ mismatch n x y := by
  obtain ⟨hr,rn,wx⟩ := hx
  obtain ⟨hs,sn,wy⟩ := hy
  have le : n/q ≤ n/r := (Nat.le_div_iff_mul_le hr.pos).mpr
    ((Nat.mul_le_mul_left _ (top.upper hr rn)).trans (Nat.div_mul_le_self _ _))
  apply le.trans
  by_cases h : r = s
  · subst s
    exact within_block wx wy ne rn
  have c := (Nat.coprime_primes hr hs).mpr h
  exact (gap_repeats c rn sn hr.two_le hs.two_le).trans (lower_gap c rn sn wx wy)

def doublePulse (q i : ℕ) := decide (i % q < 2)

theorem double_word (h : 3 ≤ q) : Word q (doublePulse q) := by
  have w : weight q (doublePulse q) = 2 := by
    have eq : (range q).filter (fun i => doublePulse q i = true) = range 2 := by
      ext i
      simp only [mem_filter,mem_range,doublePulse,decide_eq_true_eq]
      constructor
      · rintro ⟨l,a⟩
        rwa [Nat.mod_eq_of_lt l] at a
      intro a
      have l : i < q := by omega
      rw [Nat.mod_eq_of_lt l]
      exact ⟨l,a⟩
    rw [weight,eq,card_range]
  exact ⟨fun i => by simp only [doublePulse,Nat.mod_mod],by omega,by omega⟩

theorem double_gap (h : 3 ≤ q) (qn : q ∣ n) :
    mismatch n (pulse q) (doublePulse q) = n/q := by
  have block : mismatch q (pulse q) (doublePulse q) = 1 := by
    have eq : (range q).filter (fun i => pulse q i ≠ doublePulse q i) = {1} := by
      ext i
      rw [mem_filter,mem_range,mem_singleton]
      by_cases l : i < q
      · simp only [l,true_and,pulse,doublePulse,Nat.mod_eq_of_lt l,ne_eq,decide_eq_decide]
        omega
      simp [l,show i ≠ 1 by omega]
    rw [mismatch,eq,card_singleton]
  have e := mismatch_repeat (word_pulse (show 2 ≤ q by omega)) (double_word h)
    dvd_rfl dvd_rfl (n/q)
  rwa [Nat.div_mul_cancel qn,block,mul_one] at e

def WordAmbiguous (n e f : ℕ) :=
  ∃ p q x y z, x ≠ y ∧ PrimeWord n p x ∧ PrimeWord n q y ∧
    mismatch n x z ≤ e ∧ mismatch n y z ≤ f

theorem TopPair.word_ambiguity (top : TopPair n p q) (e f : ℕ) :
    WordAmbiguous n e f ↔ n/q ≤ e+f := by
  constructor
  · rintro ⟨r,s,x,y,z,ne,hx,hy,a,b⟩
    exact (top.separate_words hx hy ne).trans ((overlap_iff x y n e f).mp ⟨z,a,b⟩)
  intro l
  have h : 3 ≤ q := lt_of_le_of_lt top.lp.two_le top.lt
  obtain ⟨z,a,b⟩ := (overlap_iff (pulse q) (doublePulse q) n e f).mpr
    ((double_gap h top.rn).le.trans l)
  refine ⟨q,q,pulse q,doublePulse q,z,?_,⟨top.rp,top.rn,word_pulse top.rp.two_le⟩,
    ⟨top.rp,top.rn,double_word h⟩,a,b⟩
  intro eq
  have u := congrFun eq 1
  simp only [pulse,doublePulse,Nat.mod_eq_of_lt (show 1 < q by omega)] at u
  contradiction

theorem threshold_word_210 (e : ℕ) : ¬ WordAmbiguous 210 e e ↔ e ≤ 14 := by
  rw [top_210.word_ambiguity]
  omega

assert_kernel_only within_block
assert_kernel_only gap_repeats
assert_kernel_only TopPair.separate_words
assert_kernel_only double_word
assert_kernel_only double_gap
assert_kernel_only TopPair.word_ambiguity
assert_kernel_only threshold_word_210
end TetraStereo.Combinatorics.Universal.Recover
