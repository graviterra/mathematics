import TetraStereo.Combinatorics.UniversalRecoverDistanceTop
import Mathlib.Tactic.Ring

/-! # The total number of positive signs already determines the prime period -/
namespace TetraStereo.Combinatorics.Universal.Recover.Pooled
open Finset
variable {n p q : ℕ} {x y : ℕ → Bool}

theorem repeat_weight (h : Word p x) (k : ℕ) : weight (k*p) x = k*weight p x := by
  simp only [weight,← Nat.count_eq_card_filter_range]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.succ_mul,Nat.count_add',h.shift (dvd_refl p),ih]

theorem amount (h : PrimeWord n p x) : weight n x = n/p * weight p x := by
  have e := repeat_weight h.2.2 (n/p)
  rwa [Nat.div_mul_cancel h.2.1] at e

theorem recover (hn : 0 < n) (h : PrimeWord n p x) : n / Nat.gcd n (weight n x) = p := by
  have e : n/p * p = n := Nat.div_mul_cancel h.2.1
  have pos : 0 < n/p := Nat.pos_of_mul_pos_right (e.symm ▸ hn)
  have cop := h.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h.2.2.2.1 h.2.2.2.2)
  have g : Nat.gcd n (weight n x) = n/p := by
    rw [amount h]
    exact (congrArg (fun l => Nat.gcd l (n/p*weight p x)) e.symm).trans
      (by rw [Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one])
  rw [g]
  exact (congrArg (fun l => l / (n/p)) e.symm).trans (Nat.mul_div_cancel_left p pos)

theorem separate (hn : 0 < n) (h : PrimeWord n p x) (k : PrimeWord n q y)
    (ne : p ≠ q) : weight n x + n/(p*q) ≤ weight n y ∨
      weight n y + n/(p*q) ≤ weight n x := by
  have w : weight n x ≠ weight n y := by
    intro eq
    exact ne ((recover hn h).symm.trans (by rw [eq,recover hn k]))
  have dv := ((Nat.coprime_primes h.1 k.1).mpr ne).mul_dvd_of_dvd_of_dvd h.2.1 k.2.1
  obtain ⟨m,e⟩ := dv
  have id : n = m*q*p := by rw [e]; ring
  have j : n = m*p*q := by rw [e]; ring
  have a := repeat_weight h.2.2 (m*q)
  have b := repeat_weight k.2.2 (m*p)
  rw [← id,mul_assoc] at a
  rw [← j,mul_assoc] at b
  have u : n/(p*q) = m := by rw [e,Nat.mul_div_cancel_left _ (Nat.mul_pos h.1.pos k.1.pos)]
  rw [a,b] at w
  rw [a,b,u]
  rcases lt_trichotomy (q * weight p x) (p * weight q y) with l|l|l
  · left
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left m l
  · exact (w (by rw [l])).elim
  right
  simpa only [Nat.mul_succ] using Nat.mul_le_mul_left m l

private theorem adjacent (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    ∃ a b : ℕ, 0 < a ∧ a < p ∧ 0 < b ∧ b < q ∧ q*a = p*b+1 := by
  have cop := (Nat.coprime_primes hp hq).mpr ne
  let z := Nat.chineseRemainder cop 1 0
  have upper : z.val < p*q := Nat.chineseRemainder_lt_mul cop _ _ hp.ne_zero hq.ne_zero
  have u : z.val % p = 1 := Eq.trans z.property.1 (Nat.mod_eq_of_lt hp.one_lt)
  have r := Nat.modEq_zero_iff_dvd.mp z.property.2
  obtain ⟨a,e⟩ := r
  have eq : q*a = p*(z.val/p)+1 := by
    have v := Nat.mod_add_div z.val p
    rw [u] at v
    omega
  have lo : 0 < a := Nat.pos_of_mul_pos_left (show 0 < q*a by omega)
  have up : a < p := Nat.lt_of_mul_lt_mul_left (by rw [← e,mul_comm q]; exact upper : q*a < q*p)
  have nz : 0 < z.val/p := by
    have l := Nat.mul_le_mul_left q lo
    have := hq.one_lt
    by_contra zero
    rw [Nat.eq_zero_of_not_pos zero,mul_zero] at eq
    omega
  exact ⟨a,_,lo,up,nz,Nat.lt_of_mul_lt_mul_left (show p*(z.val/p) < p*q by omega),eq⟩

def block (p a i : ℕ) := decide (i%p < a)

theorem block_weight {a : ℕ} (hi : a < p) : weight p (block p a) = a := by
  have e : ((range p).filter fun i => block p a i = true) = range a := by
    ext i
    simp only [mem_filter,mem_range,block,decide_eq_true_eq]
    constructor
    · rintro ⟨u,v⟩
      rwa [Nat.mod_eq_of_lt u] at v
    intro u
    exact ⟨u.trans hi,by rwa [Nat.mod_eq_of_lt (u.trans hi)]⟩
  rw [weight,e,card_range]

theorem block_word {a : ℕ} (lo : 0 < a) (hi : a < p) : Word p (block p a) :=
  ⟨fun i => by simp [block],(block_weight hi).symm ▸ lo,by rwa [block_weight hi]⟩

theorem sharp (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (pn : p ∣ n) (qn : q ∣ n) :
    ∃ x y, PrimeWord n p x ∧ PrimeWord n q y ∧ weight n x = weight n y + n/(p*q) := by
  obtain ⟨a,b,l,u,j,k,eq⟩ := adjacent hp hq ne
  have i := block_word l u
  have r := block_word j k
  refine ⟨_,_,⟨hp,pn,i⟩,⟨hq,qn,r⟩,?_⟩
  obtain ⟨m,e⟩ := ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd pn qn
  have id : n = m*q*p := by rw [e]; ring
  have v : n = m*p*q := by rw [e]; ring
  have c := repeat_weight i (m*q)
  have d := repeat_weight r (m*p)
  rw [← id,mul_assoc,block_weight u] at c
  rw [← v,mul_assoc,block_weight k] at d
  rw [c,d,e,Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos),eq,Nat.mul_succ]

assert_kernel_only recover
assert_kernel_only separate
assert_kernel_only sharp
end TetraStereo.Combinatorics.Universal.Recover.Pooled
