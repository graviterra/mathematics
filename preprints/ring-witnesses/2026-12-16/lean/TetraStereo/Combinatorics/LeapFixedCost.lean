import TetraStereo.Combinatorics.UniversalRecoverSchedules

/-! # Minimum schedule lengths for the 210-ring by required distance -/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed

open Finset Sparse

def cost (d : ℕ) : ℕ :=
  ([7,10,15,18,21,24,28,30,34,35,40,44,47,52,55,
    59,63,65,69,70,75,79,82,87,90,94,98,100,104,105,
    110,114,117,122,125,129,133,135,139,140,145,149,152,157,160,
    164,168,170,174,175,180,184,187,192,195,199,203,205,209,210] : List ℕ).getD (d-1) 0

theorem at_one {m : ℕ} {L : Fin m → ℕ} (h : Design 210 1 L) : cost 1 ≤ m :=
  least_seven.2 ⟨L,h⟩

theorem at_three {m : ℕ} {L : Fin m → ℕ} (h : Design 210 3 L) : cost 3 ≤ m :=
  least_fifteen.2 ⟨L,h⟩

theorem at_59 {m : ℕ} {L : Fin m → ℕ} (h : Design 210 59 L) : cost 59 ≤ m :=
  least_209.2 ⟨L,h⟩

assert_kernel_only at_one
assert_kernel_only at_three
assert_kernel_only at_59

end TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed
