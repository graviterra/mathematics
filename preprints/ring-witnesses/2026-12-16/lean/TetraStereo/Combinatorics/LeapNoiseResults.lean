import TetraStereo.Combinatorics.LeapNoiseBridge
import TetraStereo.Combinatorics.LeapFixedTable

/-! # Exact reading costs for arbitrary errors and known erasures on 210 sites -/
namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed.Noise
open TetraStereo.Combinatorics.Universal.Recover.Reading.Noise
variable {m t e : ℕ}

/-- Distinct sites of the ring, with the finite decoder correct for all records. -/
def lengths (t e : ℕ) := {m : ℕ | ∃ L : Fin m → ℕ,
  Correct (decode 210 t e L) 210 t e L ∧ Function.Injective L ∧ ∀ i, L i < 210}

theorem lengths_eq (t e : ℕ) : lengths t e = Fixed.lengths (2*t+e+1) := by
  ext m
  simp only [lengths,Fixed.lengths,Set.mem_setOf_eq,
    decode_iff_design (show 0 < 210 by decide)]

theorem optimal (h : 2*t+e ≤ 59) :
    IsLeast (lengths t e) (cost (2*t+e+1)) := by
  rw [lengths_eq]
  exact Fixed.optimal (by omega) (by omega)

theorem possible : (lengths t e).Nonempty ↔ 2*t+e ≤ 59 := by
  rw [lengths_eq,Fixed.possible_distance (by omega)]
  omega

/-- This lower bound allows arbitrary decoders and repeated readings. -/
theorem lower {L : Fin m → ℕ} {f : Record m → Option ℕ} (h : 2*t+e ≤ 59)
    (ok : Correct f 210 t e L) : cost (2*t+e+1) ≤ m :=
  Fixed.bound (by omega) (by omega) (unique_iff_design.mp ok.unique)

/-- Allow any decoder at all. The index set of y is always Fin m,
the set of measurement slots, while sites lie in the 210-ring. -/
def arbitrary (t e : ℕ) := {m : ℕ | ∃ (L : Fin m → ℕ) (f : Record m → Option ℕ),
  Correct f 210 t e L ∧ Function.Injective L ∧ ∀ i, L i < 210}

theorem arbitrary_eq (t e : ℕ) : arbitrary t e = lengths t e := by
  ext m
  constructor
  · rintro ⟨L,f,h,a,b⟩
    exact ⟨L,(decode_iff_design (by decide : 0 < 210)).mpr
      (unique_iff_design.mp h.unique),a,b⟩
  rintro ⟨L,h,a,b⟩
  exact ⟨L,_,h,a,b⟩

theorem arbitrary_optimal (h : 2*t+e ≤ 59) :
    IsLeast (arbitrary t e) (cost (2*t+e+1)) := by
  rw [arbitrary_eq]
  exact optimal h

theorem arbitrary_possible : (arbitrary t e).Nonempty ↔ 2*t+e ≤ 59 := by
  rw [arbitrary_eq]
  exact possible

theorem errors_only : (arbitrary t 0).Nonempty ↔ t ≤ 29 := by
  rw [arbitrary_possible]
  omega

theorem erasures_only : (arbitrary 0 e).Nonempty ↔ e ≤ 59 := by
  rw [arbitrary_possible]
  omega

theorem at_29_errors : IsLeast (lengths 29 0) 209 := optimal (by decide : 2*29+0 ≤ 59)
theorem at_29_and_one : IsLeast (lengths 29 1) 210 := optimal (by decide : 2*29+1 ≤ 59)
theorem at_59_erasures : IsLeast (lengths 0 59) 210 := optimal (by decide : 2*0+59 ≤ 59)

assert_kernel_only lengths_eq
assert_kernel_only optimal
assert_kernel_only possible
assert_kernel_only lower
assert_kernel_only arbitrary_eq
assert_kernel_only arbitrary_optimal
assert_kernel_only arbitrary_possible
assert_kernel_only errors_only
assert_kernel_only erasures_only
assert_kernel_only at_29_errors
assert_kernel_only at_29_and_one
assert_kernel_only at_59_erasures
end TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed.Noise
