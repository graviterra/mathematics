import TetraStereo.Combinatorics.WideRows

/-! # The first two independent directions in a recurring family -/
namespace Zakharov

open Filter Finset
open scoped Classical

theorem L_positive (d : ℕ) : 1 ≤ L d := by
  apply le_csSup (lBounded d)
  refine ⟨fun _ _ => 0, ?_⟩
  intro w _
  obtain ⟨i,j,h⟩ := w.mixed
  exact h (Subsingleton.elim _ _)

namespace Family
variable {d n : ℕ}

def Free (f : Family d n) {k : ℕ} (b : Fin k → Row (Fin n)) :=
  ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin k → ZMod (f.p j),
    (∀ i, c + ∑ l, a l * (b l i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ l, a l = 0

theorem first_row (f : Family d n) [Nontrivial (Fin n)] :
    ∃ b : Fin 1 → Row (Fin n), (∀ l, f.Global (b l)) ∧ f.Free b := by
  obtain ⟨r,hr,i,k,hik⟩ := f.varies
  refine ⟨fun _ => r,fun _ => hr,?_⟩
  refine (f.eventually_ne (sub_ne_zero.mpr hik)).mono fun j hn c v h => ?_
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  simp only [Fin.sum_univ_one] at h
  have hz : v 0 = 0 := by
    have e : v 0 * ((r i - r k : ℤ) : ZMod (f.p j)) = 0 := by
      rw [Int.cast_sub,mul_sub]
      exact sub_eq_zero.mpr (add_left_cancel ((h i).trans (h k).symm))
    exact (mul_eq_zero.mp e).resolve_right hn
  exact ⟨by simpa only [hz,zero_mul,add_zero] using h i,by intro l; fin_cases l; exact hz⟩

theorem plane_free (f : Family d n) {r s : Row (Fin n)} {t a i : Fin n}
    (ha : r a < r t) (har : area r s t a i ≠ 0) : f.Free ![r,s] := by
  refine ((f.eventually_ne har).and
    (f.eventually_ne (sub_ne_zero.mpr ha.ne))).mono fun j hj c v h => ?_
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  have eq (k : Fin n) : v 0 * ((r k:ZMod (f.p j))-r t) + v 1 * ((s k:ZMod (f.p j))-s t) = 0 := by
    have q := h k
    have p := h t
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at q p
    linear_combination q - p
  have e1 : v 1 * (area r s t a i : ZMod (f.p j)) = 0 := by
    simp only [area, Int.cast_sub,Int.cast_mul]
    linear_combination ((r a:ZMod (f.p j))-r t) * eq i - ((r i:ZMod (f.p j))-r t) * eq a
  have h1 := (mul_eq_zero.mp e1).resolve_right hj.1
  have e0 : v 0 * ((r a - r t : ℤ) : ZMod (f.p j)) = 0 := by
    simpa only [h1,zero_mul,add_zero,Int.cast_sub] using eq a
  have h0 := (mul_eq_zero.mp e0).resolve_right hj.2
  refine ⟨?_,?_⟩
  · simpa only [Fin.sum_univ_two,h0,h1,zero_mul,add_zero] using h t
  · intro l
    fin_cases l
    · exact h0
    · exact h1

/-- A recurring family exceeding the doubling bound either detects a
failure in the previous dimension or has a two-dimensional bounded image. -/
theorem plane (f : Family (d+1) n) (st : Stabilizes d) (hn : 2*L d < n) :
    ∃ b : Fin 2 → Row (Fin n), (∀ l, f.Global (b l)) ∧ f.Free b := by
  have hn' : 1 < n := by have := L_positive d; omega
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn')
  obtain ⟨r,hr,i,j,hij⟩ := f.varies
  obtain ⟨a,_,ha⟩ := univ.exists_min_image r univ_nonempty
  obtain ⟨b,_,hb⟩ := univ.exists_max_image r univ_nonempty
  have hab : r a ≠ r b := by
    have := ha i (mem_univ _)
    have := hb i (mem_univ _)
    have := ha j (mem_univ _)
    have := hb j (mem_univ _)
    omega
  have h3 : ¬ ∀ k, r k = r a ∨ r k = r b := fun e => hn.not_ge (f.two_levels st hr hab e)
  push_neg at h3
  obtain ⟨t,hta,htb⟩ := h3
  have hat := lt_of_le_of_ne (ha t (mem_univ _)) hta.symm
  have htb' := lt_of_le_of_ne (hb t (mem_univ _)) htb
  obtain ⟨s,hs,k,hk⟩ := f.third_level r _ _ _ hat htb'
  refine ⟨![r,s],?_,f.plane_free hat hk⟩
  intro l
  fin_cases l
  · exact hr
  · exact hs

assert_kernel_only first_row
assert_kernel_only plane
end Family
end Zakharov
