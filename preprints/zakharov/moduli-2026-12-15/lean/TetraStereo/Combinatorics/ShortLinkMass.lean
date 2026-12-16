import TetraStereo.Combinatorics.ShortKernelFive

/-!
# The mass semigroup of six balanced multiplicities

The four balance equations leave two free counts, of weights nine and
ten. Division by nine gives a membership test and the sharp conductor
of this semigroup.
-/

namespace Zakharov.Link

def Hit (n : ℕ) : Prop := ∃ x y : ℕ, n = 9*x + 10*y

theorem hit_iff (n : ℕ) : Hit n ↔ n % 9 ≤ n / 9 := by
  constructor
  · rintro ⟨x,y,h⟩
    have : n % 9 ≤ y := by omega
    omega
  · intro h
    exact ⟨n / 9 - n % 9, n % 9, by omega⟩

theorem hits (n : ℕ) (h : 72 ≤ n) : Hit n :=
  (hit_iff n).mpr (by omega)

theorem miss : ¬ Hit 71 := by
  rw [hit_iff]
  decide +kernel

theorem mass {a b c d e f n : ℕ} (total : a+b+c+d+e+f = n)
    (h0 : (c:ℤ)-d-e-f=0) (h1 : -(a:ℤ)-d-e+f=0)
    (h2 : -(a:ℤ)+b-d+e-f=0) (h3 : -(b:ℤ)+c-d+e-f=0) :
    Hit n :=
  ⟨a,d,by omega⟩

assert_kernel_only hit_iff
assert_kernel_only hits
assert_kernel_only miss
assert_kernel_only mass
#print axioms Zakharov.Link.mass

end Zakharov.Link
