import TetraStereo.Combinatorics.ShortLinkDivisor

/-!
# Removing one prime digit from an integral affine reading

Lift the modular coefficients by integer representatives. Subtracting
their affine function leaves a row divisible pointwise by p. Dividing
the rational affine expression by p proves the quotient is again an
integral row in the rational affine space.
-/

namespace Zakharov.Link

theorem digit {ι : Type} {d p : ℕ} [Fact p.Prime] (X : Configuration ι d)
    (r : Row ι) (hq : Short.affine (fun i j => (X i j : ℚ)) r)
    (hp : Short.affine (reduce p X) r) :
    ∃ c : ℤ, ∃ u : Fin d → ℤ, ∃ s : Row ι,
      Short.affine (fun i j => (X i j : ℚ)) s ∧
      ∀ i, r i = c + (∑ j, u j * X i j) + (p:ℤ) * s i := by
  obtain ⟨a,b,he⟩ := hp
  let c : ℤ := a.val
  let u : Fin d → ℤ := fun j => (b j).val
  have div (i : ι) : (p:ℤ) ∣ r i - (c + ∑ j, u j * X i j) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul, c, u,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    exact sub_eq_zero.mpr (he i)
  choose s hs using div
  refine ⟨c,u,s,?_,fun i => ?_⟩
  · obtain ⟨a',b',he'⟩ := hq
    have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    refine ⟨(a' - c) / p,fun j => (b' j - u j) / p,fun i => ?_⟩
    have eq := congrArg (Int.cast (R := ℚ)) (hs i)
    simp only [Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, he' i] at eq
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div, sub_mul,
      Finset.sum_sub_distrib]
    apply (eq_div_iff nz).mpr
    rw [mul_comm, ← eq]
    ring
  · rw [← hs i]
    ring

assert_kernel_only digit
#print axioms Zakharov.Link.digit
end Zakharov.Link
