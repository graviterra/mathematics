import TetraStereo.Combinatorics.ShortKernelFive

/-!
# Extreme averages of a six-site link

A coordinate of an integral average of ternary points is zero or an
endpoint. In the endpoint case the support lies on the corresponding
face. For these six sites the remaining coordinates then force a single
site whenever the total mass is odd.
-/
namespace Zakharov.Link

private theorem options {n : ℕ} {x : ℤ} (h : (n:ℤ) ∣ x)
    (lo : -(n:ℤ) ≤ x) (hi : x ≤ n) :
    x = -(n:ℤ) ∨ x = n ∨ x = 0 := by
  by_cases l : x = -(n:ℤ)
  · exact Or.inl l
  by_cases u : x = n
  · exact Or.inr (Or.inl u)
  exact Or.inr (Or.inr (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)))

theorem extreme {a b c d e f n : ℕ} (ho : Odd n) (total : a+b+c+d+e+f = n)
    (h0 : (n:ℤ) ∣ (c:ℤ)-d-e-f) (h1 : (n:ℤ) ∣ -(a:ℤ)-d-e+f)
    (h2 : (n:ℤ) ∣ -(a:ℤ)+b-d+e-f) (h3 : (n:ℤ) ∣ -(b:ℤ)+c-d+e-f) :
    (a=n ∨ b=n ∨ c=n ∨ d=n ∨ e=n ∨ f=n) ∨
    ((c:ℤ)-d-e-f=0 ∧ -(a:ℤ)-d-e+f=0 ∧ -(a:ℤ)+b-d+e-f=0 ∧ -(b:ℤ)+c-d+e-f=0) := by
  obtain ⟨k,hk⟩ := ho
  have s0 := options h0 (by omega) (by omega)
  have s1 := options h1 (by omega) (by omega)
  have s2 := options h2 (by omega) (by omega)
  have s3 := options h3 (by omega) (by omega)
  clear h0 h1 h2 h3
  omega

assert_kernel_only extreme
end Zakharov.Link
