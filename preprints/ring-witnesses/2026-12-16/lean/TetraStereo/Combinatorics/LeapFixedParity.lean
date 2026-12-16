import TetraStereo.Combinatorics.LeapFixedMargin

/-!
# Excluding one fewer reading for distances 6 through 60

The finite arithmetic check ranges over the two odd-degree counts, not
over schedules. Each side has the same parity as the number of readings.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed

open Finset Sparse

def feasible (d m i j : ℕ) :=
  load 5 i (floorDeg m d 7 j) ≤ m ∧ load 7 j (floorDeg m d 5 i) ≤ m

instance (d m i j : ℕ) : Decidable (feasible d m i j) := by
  unfold feasible
  infer_instance

variable {m d : ℕ} {L : Fin m → Fin 5} {R : Fin m → Fin 7}

theorem necessary (h : Separates d L R) : feasible d m (odds L) (odds R) :=
  ⟨load_le h (by decide) (Or.inr rfl),load_le h.symm (by decide) (Or.inl rfl)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem parity_check :
    ∀ d ∈ List.range 61, 6 ≤ d →
      ∀ a ∈ List.range 3, ∀ b ∈ List.range 4,
      let m := cost d - 1
      ¬ feasible d m (2*a + m%2) (2*b + m%2) := by
  decide +kernel

theorem parity_bound (lo : 6 ≤ d) (hi : d ≤ 60) (h : Separates d L R) : cost d ≤ m := by
  by_contra! cheap
  let t := cost d - 1
  obtain ⟨A,B,sep⟩ := pad h (show m ≤ t by unfold t; omega)
  obtain ⟨il,ip⟩ := odd_count A
  obtain ⟨jl,jp⟩ := odd_count B
  have i : 2*(odds A/2) + t%2 = odds A := by omega
  have j : 2*(odds B/2) + t%2 = odds B := by omega
  have no := parity_check d (List.mem_range.mpr (by omega)) lo
    (odds A/2) (List.mem_range.mpr (by omega)) (odds B/2) (List.mem_range.mpr (by omega))
  change ¬ feasible d t (2*(odds A/2) + t%2) (2*(odds B/2) + t%2) at no
  rw [i,j] at no
  exact no (necessary sep)

assert_kernel_only necessary
assert_kernel_only parity_check
assert_kernel_only parity_bound

end TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed
