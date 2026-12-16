import TetraStereo.Combinatorics.LeapRailSeed
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq

/-! # A private odd valuation for every component on the infinite chain -/
namespace TetraStereo.Combinatorics.Universal.Rail
noncomputable section

private theorem modSeven (i : ℕ) : N i ≡ 1 [MOD 7] ∧ D i ≡ 1 [MOD 7] := by
  induction i with
  | zero => rw [N_zero,D_zero]; decide
  | succ i ih =>
    obtain ⟨a,b⟩ := ih
    have e : R i 2 + 9 * N i = D i := by
      have h := seed_bound i
      change D i - 9*N i + _ = _
      omega
    have u : R i 0 ≡ 5 [MOD 7] := b.add ((Nat.ModEq.refl 4).mul a)
    have v : R i 1 ≡ 6 [MOD 7] := b.add ((Nat.ModEq.refl 5).mul a)
    have w : R i 2 ≡ 6 [MOD 7] := by
      apply Nat.ModEq.add_right_cancel ((Nat.ModEq.refl 9).mul a)
      rw [e]; exact b.trans (by decide)
    rw [N_succ,D_succ]
    exact ⟨(((((Nat.ModEq.refl 3).mul a).mul u).mul v).mul w).trans (by decide),
      ((Nat.ModEq.refl 4096).mul (b.pow 4)).trans (by decide)⟩

private theorem residue (i : ℕ) (j : Fin 3) : R i j % 7 = 5 ∨ R i j % 7 = 6 := by
  obtain ⟨a,b⟩ := modSeven i
  change N i % 7 = 1 at a
  change D i % 7 = 1 at b
  have h := seed_bound i
  fin_cases j
  · change (D i + 4*N i) % 7 = 5 ∨ (D i + 4*N i) % 7 = 6; omega
  · change (D i + 5*N i) % 7 = 5 ∨ (D i + 5*N i) % 7 = 6; omega
  · change (D i - 9*N i) % 7 = 5 ∨ (D i - 9*N i) % 7 = 6; omega

private theorem has_mark (n : ℕ) (ns : n % 7 = 5 ∨ n % 7 = 6) :
    ∃ p, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ n ∧ n.factorization p % 2 = 1 := by
  by_contra h
  have key (p : ℕ) (ne : p ≠ 2) : n.factorization p % 2 = 0 := by
    by_cases z : n.factorization p = 0
    · rw [z]
    obtain ⟨hp,hd,_⟩ := show p.Prime ∧ p ∣ n ∧ n ≠ 0 by
      rw [Nat.factorization_eq_zero_iff] at z
      push Not at z
      exact z
    have hne : n.factorization p % 2 ≠ 1 := fun e => h ⟨p,hp,ne,hd,e⟩
    omega
  let P : ℕ → Prop := fun a => ∃ t : ℕ, a ≡ t ^ 2 [MOD 7]
  have ok : P (n.factorization.prod (· ^ ·)) := by
    unfold Finsupp.prod
    apply Finset.prod_induction _ P
    · rintro a b ⟨t,u⟩ ⟨s,v⟩
      exact ⟨t*s,by rw [mul_pow]; exact u.mul v⟩
    · exact ⟨1,by decide⟩
    intro p _
    by_cases e : p = 2
    · subst p
      exact ⟨3^n.factorization 2,by
        rw [pow_right_comm]
        exact (show 2 ≡ 3^2 [MOD 7] by decide).pow _⟩
    have b : n.factorization p = 2*(n.factorization p / 2) := by have := key p e; omega
    exact ⟨p^(n.factorization p/2),by
      rw [← pow_mul, mul_comm (n.factorization p / 2),← b]⟩
  rw [Nat.factorization_prod_pow_eq_self (by omega)] at ok
  obtain ⟨t,ht⟩ := ok
  have small : ∀ k : Fin 7, k.val^2 % 7 ≠ 5 ∧ k.val^2 % 7 ≠ 6 := by decide
  obtain ⟨a,b⟩ := small ⟨t%7,Nat.mod_lt _ (by decide)⟩
  have e : n % 7 = (t % 7)^2 % 7 :=
    ht.trans ((show t ≡ t % 7 [MOD 7] from (Nat.mod_mod _ _).symm).pow 2)
  rw [e] at ns
  exact ns.elim a b

theorem D_power (i : ℕ) : ∃ t : ℕ, D i = 2^t := by
  induction i with
  | zero => exact ⟨18,D_zero⟩
  | succ i ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨12+t*4,by rw [D_succ,h,pow_add,pow_mul]; rfl⟩

private theorem divides_future {p i : ℕ} (h : p ∣ N i) {k : ℕ} (le : i ≤ k) : p ∣ N k := by
  induction k,le using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [N_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ih 3) _) _) _

private theorem avoid_D {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 2) (i : ℕ) : ¬p ∣ D i := by
  obtain ⟨_,d⟩ := D_power i
  rw [d]
  exact fun t => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow t))

private theorem avoid_N {p i : ℕ} {j : Fin 3} (hp : Nat.Prime p) (h : p ≠ 2)
    (d : p ∣ R i j) : ¬p ∣ N i := by
  intro t
  apply avoid_D hp h i
  have e := seed_bound i
  fin_cases j
  · exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right t 4)).mpr d
  · exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right t 5)).mpr d
  · rw [show D i = R i 2 + 9*N i from by change _ = D i - 9*N i + _; omega]
    exact dvd_add d (dvd_mul_of_dvd_right t 9)

private theorem next_mark {i p : ℕ} {j : Fin 3} (d : p ∣ R i j) : p ∣ N (i+1) := by
  rw [N_succ]
  fin_cases j
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
  · exact dvd_mul_of_dvd_right d _

private theorem mark_unique {p i k : ℕ} {j l : Fin 3} (hp : Nat.Prime p) (h : p ≠ 2)
    (d : p ∣ R i j) (e : p ∣ R k l) : (i,j) = (k,l) := by
  have hi : i = k := by
    rcases lt_trichotomy i k with a|a|a
    · exact (avoid_N hp h e (divides_future (next_mark d) a)).elim
    · exact a
    exact (avoid_N hp h d (divides_future (next_mark e) a)).elim
  subst k
  have a := avoid_N hp h d
  have b : p ≠ 13 := by
    rintro rfl
    exact a (divides_future (i := 0) (by rw [N_zero]; decide) (Nat.zero_le _))
  have f : p ≠ 7 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd d
    have := residue i j
    omega
  have eq : R i 0 = R i 2 + 13*N i ∧ R i 1 = R i 2 + 14*N i ∧
      R i 1 = R i 0 + N i := by
    have := seed_bound i
    change D i + 4*N i = D i - 9*N i + 13*N i ∧ D i + 5*N i =
      D i - 9*N i + 14*N i ∧ D i + 5*N i = D i + 4*N i + N i
    omega
  have no01 (u : p ∣ R i 0) (v : p ∣ R i 1) : False :=
    a ((Nat.dvd_add_iff_right u).mpr (eq.2.2 ▸ v))
  have no02 (u : p ∣ R i 0) (v : p ∣ R i 2) : False := by
    have k := (Nat.dvd_add_iff_right v).mpr (show p ∣ R i 2 + 13*N i from eq.1 ▸ u)
    exact b ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp
      ((hp.dvd_mul.mp k).resolve_right a))
  have no12 (u : p ∣ R i 1) (v : p ∣ R i 2) : False := by
    have k := (Nat.dvd_add_iff_right v).mpr (show p ∣ R i 2 + 14*N i from eq.2.1 ▸ u)
    have t : p ∣ 2*7 := (hp.dvd_mul.mp k).resolve_right a
    exact (hp.dvd_mul.mp t).elim
      (fun z => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp z))
      (fun z => f ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp z))
  fin_cases j <;> fin_cases l <;> first
    | rfl
    | exact (no01 d e).elim
    | exact (no01 e d).elim
    | exact (no02 d e).elim
    | exact (no02 e d).elim
    | exact (no12 d e).elim
    | exact (no12 e d).elim

def rad (i : ℕ) (j : Fin 3) := R i j * (3*D i)

theorem rad_pos (i : ℕ) (j : Fin 3) : 0 < rad i j :=
  Nat.mul_pos (R_pos i j) (Nat.mul_pos (by decide) (D_pos i))

theorem private_prime (i : ℕ) (j : Fin 3) :
    ∃ p : ℕ, (rad i j).factorization p % 2 = 1 ∧
      ∀ k l, p ∣ rad k l → (i,j) = (k,l) := by
  obtain ⟨p,hp,h,d,e⟩ := has_mark _ (residue i j)
  have no (k : ℕ) : ¬p ∣ 3*D k := by
    intro t
    have q := (hp.dvd_mul.mp t).resolve_right (avoid_D hp h k)
    have a : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp q
    subst p
    exact avoid_N hp h d (divides_future (i := 0) (by rw [N_zero]; decide) (Nat.zero_le _))
  refine ⟨p,?_,fun k l t => mark_unique hp h d ((hp.dvd_mul.mp t).resolve_right (no k))⟩
  rw [rad,Nat.factorization_mul (R_pos i j).ne'
    (Nat.mul_pos (by decide) (D_pos i)).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (no i),add_zero,e]

assert_kernel_only private_prime
end
end TetraStereo.Combinatorics.Universal.Rail
