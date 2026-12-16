import TetraStereo.Combinatorics.UniversalRecoverDistanceWord

/-! # Fundamental period as the subgroup of permitted shifts -/
namespace TetraStereo.Combinatorics.Universal.Recover


/-- The binary block varies, and its shift stabilizer is precisely the multiples of p. -/
def Primitive (p : ℕ) (x : ℕ → Bool) : Prop :=
  Word p x ∧ ∀ t : ℕ, (∀ i : ℕ, x (i+t) = x i) → p ∣ t

variable {p q : ℕ} {x : ℕ → Bool}

theorem primitive_pulse (h : 2 ≤ p) : Primitive p (pulse p) := by
  refine ⟨word_pulse h,fun t ht => ?_⟩
  have := ht 0
  simpa [pulse,Nat.dvd_iff_mod_eq_zero] using this

theorem Primitive.unique (hp : Primitive p x) (hq : Primitive q x) : p = q :=
  Nat.dvd_antisymm (hp.2 q (hq.1.shift dvd_rfl)) (hq.2 p (hp.1.shift dvd_rfl))

assert_kernel_only primitive_pulse
assert_kernel_only Primitive.unique
end TetraStereo.Combinatorics.Universal.Recover
