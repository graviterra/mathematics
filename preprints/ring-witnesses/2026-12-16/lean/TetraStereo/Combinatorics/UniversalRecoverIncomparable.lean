import TetraStereo.Combinatorics.UniversalRecoverBundle

/-! # Exact distance when neither fundamental period divides the other -/
namespace TetraStereo.Combinatorics.Universal.Recover


open Finset

variable {g p q n : ℕ} {x y : ℕ → Bool}

/-- Scaling both periods by the same factor inserts g−1 matching zeros between pulses. -/
theorem dilate_pulses (hg : 0 < g) (p q n : ℕ) :
    mismatch (g*n) (pulse (g*p)) (pulse (g*q)) = mismatch n (pulse p) (pulse q) := by
  have dil (a i : ℕ) : pulse (g*a) (g*i) = pulse a i := by
    simp [pulse,← Nat.dvd_iff_mod_eq_zero,Nat.mul_dvd_mul_iff_left hg]
  symm
  refine card_bij (fun i _ => g*i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨l,r⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp l) hg),
      by rwa [dil,dil]⟩
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left hg eq
  intro i hi
  obtain ⟨l,r⟩ := mem_filter.mp hi
  have div : g ∣ i := by
    by_contra h
    have a : ¬ g*p ∣ i := fun z => h (dvd_trans (dvd_mul_right g p) z)
    have b : ¬ g*q ∣ i := fun z => h (dvd_trans (dvd_mul_right g q) z)
    simp [pulse,← Nat.dvd_iff_mod_eq_zero,a,b] at r
  obtain ⟨k,rfl⟩ := div
  rw [dil,dil] at r
  exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp l)),r⟩,rfl⟩

/-- Write the two periods as gp,gq with p,q coprime and both greater than one. -/
theorem incomparable_minimum (hg : 0 < g) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (cop : p.Coprime q) (div : g*(p*q) ∣ n) :
    IsLeast {d : ℕ | ∃ x y, Primitive (g*p) x ∧ Primitive (g*q) y ∧ mismatch n x y = d}
      (n / (g*(p*q)) * (p+q-2)) := by
  letI : NeZero p := ⟨by omega⟩
  letI : NeZero q := ⟨by omega⟩
  have pp := primitive_pulse (hp.trans (Nat.le_mul_of_pos_left p hg))
  have qq := primitive_pulse (hq.trans (Nat.le_mul_of_pos_left q hg))
  have a := Nat.mul_dvd_mul_left g (dvd_mul_right p q)
  have b := Nat.mul_dvd_mul_left g (dvd_mul_left q p)
  have rep (u v : ℕ → Bool) (l : Primitive (g*p) u) (r : Primitive (g*q) v) :
      mismatch n u v = n / (g*(p*q)) * mismatch (g*(p*q)) u v := by
    rw [← mismatch_repeat l.1 r.1 a b,Nat.div_mul_cancel div]
  refine ⟨⟨_,_,pp,qq,?_⟩,?_⟩
  · rw [rep _ _ pp qq,dilate_pulses hg,pulse_gap cop (dvd_mul_right p q)
      (dvd_mul_left q p) hp hq,gap,Nat.div_self (Nat.mul_pos (by omega) (by omega)),one_mul]
  rintro _ ⟨u,v,l,r,rfl⟩
  rw [rep _ _ l r]
  exact Nat.mul_le_mul_left _ (Bundle.packet_bound hg hp hq cop l r)

assert_kernel_only dilate_pulses
assert_kernel_only incomparable_minimum
end TetraStereo.Combinatorics.Universal.Recover
