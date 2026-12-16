import TetraStereo.Combinatorics.UniversalRecoverSchedules
import Mathlib.Algebra.BigOperators.Fin

/-!
# The critical pair for fixed schedules

Average all singleton cuts. Each reading contributes to precisely
p+q−2 of the pq cuts. Every other pair has strictly higher uniform
relative distance when the second largest prime is at least three.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual

open Finset Sparse

variable {n p q m d r s : ℕ}

theorem average {L : Fin m → Fin p} {R : Fin m → Fin q}
    (h : Separates d L R) (hp : 1 < p) (hq : 1 < q) :
    d * (p*q) ≤ m * (p+q-2) := by
  have c := sum_le_sum (s := univ) (fun i _ => (row_bound h hp hq i).1)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,total] at c
  have eq : m*(p+q-2) + 2*m = q*m + p*m := by
    rw [Nat.mul_comm 2,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    ring
  rw [show d*(p*q) = p*(q*d) by ring]
  omega

theorem lower (top : TopPair n p q) {L : Fin m → ℕ} (h : Design n d L) :
    d*(p*q) ≤ m*(p+q-2) := by
  letI : NeZero p := ⟨top.lp.ne_zero⟩
  letI : NeZero q := ⟨top.rp.ne_zero⟩
  exact average (h p q top.lp top.ln top.rp top.rn top.lt) top.lp.one_lt top.rp.one_lt

theorem append {a b : ℕ} {L : Fin m → ℕ} {R : Fin a → ℕ}
    (h : Design n d L) (g : Design n b R) :
    Design n (d+b) (Fin.append L R) := by
  intro p q _ _ hp pn hq qn lt u v hu hv
  let f (i : Fin (m+a)) :=
    if u (project (Fin.append L R) p i) ≠ v (project (Fin.append L R) q i)
    then 1 else (0 : ℕ)
  have e := Fin.sum_univ_add f
  have x := Nat.add_le_add (h p q hp pn hq qn lt u v hu hv) (g p q hp pn hq qn lt u v hu hv)
  simp only [f,project,Fin.append_left,Fin.append_right,sum_boole,Nat.cast_id] at e
  unfold project
  rw [e]
  exact x

private theorem cross {a b c : ℕ} (ab : a ≤ b) (hc : 2 ≤ c) :
    (b+c-2)*a + (b-a)*(c-2) = (a+c-2)*b := by
  rw [Nat.add_sub_assoc hc,Nat.add_sub_assoc hc]
  calc
    _ = a*b + (a+(b-a))*(c-2) := by ring
    _ = _ := by rw [Nat.add_sub_of_le ab]; ring

theorem strict_slope (hp : 3 ≤ p) (pq : p < q) (hr : 2 ≤ r)
    (rs : r < s) (rp : r ≤ p) (sq : s ≤ q) (ne : ¬ (r = p ∧ s = q)) :
    (p+q-2)*(r*s) < (r+s-2)*(p*q) := by
  have a := cross rp (show 2 ≤ q by omega)
  have b := cross sq hr
  have pos : 0 < (p-r)*(q-2)*s + (q-s)*(r-2)*p := by
    by_cases e : r = p
    · exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) _
  have eq : (p+q-2)*(r*s) + ((p-r)*(q-2)*s + (q-s)*(r-2)*p) = (r+s-2)*(p*q) := by
    calc
      _ = ((p+q-2)*r + (p-r)*(q-2))*s + (q-s)*(r-2)*p := by ring
      _ = ((q+r-2)*s + (q-s)*(r-2))*p := by rw [a,Nat.add_comm q r]; ring
      _ = _ := by rw [b,Nat.add_comm s r]; ring
  omega

theorem strict_gap (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p)
    (hr : r.Prime) (rn : r ∣ n) (hs : s.Prime) (sn : s ∣ n) (rs : r < s)
    (ne : ¬ (r = p ∧ s = q)) : gap n p q < gap n r s := by
  have sq := top.upper hs sn
  have rp := top.maximal r hr rn (rs.trans_le sq).ne
  have b := Nat.mul_lt_mul_of_pos_left (strict_slope hp top.lt hr.two_le rs rp sq ne) hn
  have pq := ((Nat.coprime_primes top.lp top.rp).mpr top.lt.ne).mul_dvd_of_dvd_of_dvd top.ln top.rn
  have uv := ((Nat.coprime_primes hr hs).mpr rs.ne).mul_dvd_of_dvd_of_dvd rn sn
  rw [← Nat.mul_assoc,← gap_scale pq,← Nat.mul_assoc n,← gap_scale uv,
    Nat.mul_assoc (gap n p q),Nat.mul_assoc (gap n r s),Nat.mul_comm (r*s) (p*q)] at b
  exact Nat.lt_of_mul_lt_mul_right b

assert_kernel_only average
assert_kernel_only lower
assert_kernel_only append
assert_kernel_only strict_slope
assert_kernel_only strict_gap

end TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual
