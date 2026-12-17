import TetraStereo.Combinatorics.LatticePeak

/-! # Keeping three separating forms independent over a prime field

Their readings at three markers have zero diagonal and strictly positive
off-diagonal entries. Both terms of the integer determinant are positive.
For every sufficiently large prime the determinant remains nonzero, even
after normalizing the last two readings at the first marker.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplex.Contraction
variable {n p : ℕ}

theorem scale_integer_form {f : (Fin 5 → ℤ) → ℤ} (d : ZMod p)
    (hf : ∃ a : ℤ, ∃ u : Fin 5 → ℤ, ∀ x, f x = a + ∑ j, u j * x j) :
    ∃ F : Space p 5 → ZMod p,
      (∃ a : ZMod p, ∃ u : Space p 5, ∀ x, F x = a + ∑ j, u j * x j) ∧
      ∀ x : Fin 5 → ℤ, F (fun j => (x j : ZMod p)) = d * (f x : ZMod p) := by
  obtain ⟨a,u,h⟩ := hf
  refine ⟨fun x => d * a + ∑ j, (d * u j) * x j, ⟨d * a, fun j => d * u j, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [h,Int.cast_add,Int.cast_sum,Int.cast_mul,mul_add,mul_sum,mul_assoc]

theorem two_prime {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
    {q r s : Fin 5 → ℤ} {f g k : (Fin 5 → ℤ) → ℤ}
    (fa : ∃ a : ℤ, ∃ u : Fin 5 → ℤ, ∀ x, f x = a + ∑ j, u j * x j)
    (ga : ∃ a : ℤ, ∃ u : Fin 5 → ℤ, ∀ x, g x = a + ∑ j, u j * x j)
    (ka : ∃ a : ℤ, ∃ u : Fin 5 → ℤ, ∀ x, k x = a + ∑ j, u j * x j)
    (fF : ∀ i ∈ F, f (fun j => b j i) = 0)
    (gG : ∀ i ∈ G, g (fun j => b j i) = 0)
    (kH : ∀ i ∈ H, k (fun j => b j i) = 0)
    (fq : f q = 0) (gr : g r = 0) (ks : k s = 0)
    (fr : 0 < f r) (fs : 0 < f s) (gq : 0 < g q) (gs : 0 < g s)
    (kq : 0 < k q) (kr : 0 < k r) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ [Fact p.Prime], ∃ f g k : Space p 5 → ZMod p,
      (∃ a : ZMod p, ∃ u : Space p 5, ∀ x, f x = a + ∑ j, u j * x j) ∧
      (∃ a : ZMod p, ∃ u : Space p 5, ∀ x, g x = a + ∑ j, u j * x j) ∧
      (∃ a : ZMod p, ∃ u : Space p 5, ∀ x, k x = a + ∑ j, u j * x j) ∧
      (∀ i ∈ F, f (fun j => (b j i : ZMod p)) = 0) ∧
      (∀ i ∈ G, g (fun j => (b j i : ZMod p)) = 0) ∧
      (∀ i ∈ H, k (fun j => (b j i : ZMod p)) = 0) ∧
      f (fun j => (q j : ZMod p)) = 0 ∧ g (fun j => (r j : ZMod p)) = 0 ∧
      k (fun j => (s j : ZMod p)) = 0 ∧
      g (fun j => (q j : ZMod p)) = 1 ∧ k (fun j => (q j : ZMod p)) = 1 ∧
      f (fun j => (r j : ZMod p)) ≠ 0 ∧
      f (fun j => (r j : ZMod p)) * g (fun j => (s j : ZMod p)) +
      f (fun j => (s j : ZMod p)) * k (fun j => (r j : ZMod p)) ≠ 0 := by
  let D := f r * g s * k q + f s * k r * g q
  have pos : 0 < D := add_pos (mul_pos (mul_pos fr gs) kq) (mul_pos (mul_pos fs kr) gq)
  refine ⟨D.natAbs + (f r).natAbs + (g q).natAbs + (k q).natAbs + 1, ?_⟩
  intro p hp inst
  have keep {t : ℤ} (ht : 0 < t) (hn : t.natAbs < p) : (t : ZMod p) ≠ 0 := by
    intro e
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
    exact hn.not_ge (by simpa only [Int.natAbs_natCast] using
      Int.natAbs_le_of_dvd_ne_zero hd ht.ne')
  have gd : (g q : ZMod p) ≠ 0 := keep gq (by omega)
  have kd : (k q : ZMod p) ≠ 0 := keep kq (by omega)
  obtain ⟨f',af,ef⟩ := scale_integer_form (1 : ZMod p) fa
  obtain ⟨g',ag,eg⟩ := scale_integer_form (g q : ZMod p)⁻¹ ga
  obtain ⟨k',ak,ek⟩ := scale_integer_form (k q : ZMod p)⁻¹ ka
  refine ⟨f',g',k',af,ag,ak,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [ef (fun j => b j i),fF i hi,Int.cast_zero,mul_zero]
  · intro i hi
    rw [eg (fun j => b j i),gG i hi,Int.cast_zero,mul_zero]
  · intro i hi
    rw [ek (fun j => b j i),kH i hi,Int.cast_zero,mul_zero]
  · rw [ef q,fq,Int.cast_zero,mul_zero]
  · rw [eg r,gr,Int.cast_zero,mul_zero]
  · rw [ek s,ks,Int.cast_zero,mul_zero]
  · rw [eg q,inv_mul_cancel₀ gd]
  · rw [ek q,inv_mul_cancel₀ kd]
  · rw [ef r,one_mul]
    exact keep fr (by omega)
  · rw [ef r,ef s,eg s,ek r,one_mul,one_mul]
    intro e
    apply keep pos (by omega)
    simp only [D,Int.cast_add,Int.cast_mul]
    have eq := congrArg (fun z : ZMod p => z * (g q : ZMod p) * (k q : ZMod p)) e
    simp only [add_mul,zero_mul] at eq
    convert eq using 1
    calc
      _ = (f r : ZMod p) * (g s : ZMod p) * ((g q : ZMod p)⁻¹ * g q) * k q +
          (f s : ZMod p) * (k r : ZMod p) * ((k q : ZMod p)⁻¹ * k q) * g q := by
        rw [inv_mul_cancel₀ gd,inv_mul_cancel₀ kd,mul_one,mul_one]
      _ = _ := by ring

assert_kernel_only two_prime
#print axioms Zakharov.Lattice.two_prime
end Zakharov.Lattice
